import ErdosGraph3.ShadowComponentSaturate

/-!
# Linear representatives of distinct components

A maximal set meeting each component in at most one
edge covers the starting family by its components. It
is linear and each subfamily has disjoint components.
-/

noncomputable section
namespace Bounds1178.Components
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Single Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r m t : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}

def Split (H E : Finset (Finset V)) : Prop :=
  ∀ ⦃e f⦄, e ∈ E → f ∈ E → Same H e f → e = f

lemma Split.mono (w : Split H E) (i : F ⊆ E) : Split H F :=
  fun _ _ p q => w (i p) (i q)

lemma Split.insert (w : Split H E) (p : e ∈ H) (n : e ∉ E.biUnion (component H)) :
    Split H (insert e E) := by
  intro f g a b d
  rcases mem_insert.mp a with rfl|i <;> rcases mem_insert.mp b with j|j
  · exact j.symm
  · exact (n (mem_biUnion.mpr ⟨g,j,mem_component.mpr ⟨p,d.rev⟩⟩)).elim
  · subst g
    exact (n (mem_biUnion.mpr ⟨f,i,mem_component.mpr ⟨p,d⟩⟩)).elim
  · exact w i j d

lemma Split.linear (w : Split H E) (i : E ⊆ H) : IsLinear E := by
  intro e p f q d
  by_contra! b
  exact d (w p q (same_of_overlap (i p) (i q) b))

lemma Split.count (w : Split H E) :
    #(E.biUnion (component H)) = ∑ e ∈ E, #(component H e) := by
  apply card_biUnion
  intro e p f q d
  exact comp_disjoint (fun r => d (w p q r))

lemma representatives (p : S ⊆ H) :
    ∃ E ⊆ S, Split H E ∧ S ⊆ E.biUnion (component H) := by
  let Z := S.powerset.filter (Split H)
  have b : ∅ ∈ Z := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ _ m => (notMem_empty _ m).elim⟩
  obtain ⟨E,m,y⟩ := exists_max_image Z card ⟨_,b⟩
  obtain ⟨i,t⟩ := mem_filter.mp m
  have w := mem_powerset.mp i
  refine ⟨E,w,t,?_⟩
  intro e j
  by_contra n
  have r : e ∉ E := fun q => n (mem_biUnion.mpr ⟨e,q,center (p j)⟩)
  have d : insert e E ∈ Z := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset j w),
    t.insert (p j) n⟩
  have l := y _ d
  rw [card_insert_of_notMem r] at l
  omega

#print axioms Split.linear
#print axioms Split.count
#print axioms representatives
end Bounds1178.Components
