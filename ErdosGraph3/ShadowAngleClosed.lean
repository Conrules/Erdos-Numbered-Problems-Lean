import ErdosGraph3.ShadowAngleTriangle

/-!
# Removing all internal angles of a closed set

Every triangle meeting one of these angles lies
entirely in the set. Thus all six ordered occurrences
of a triangle are removed in the same step.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def inside (A : Finset (Finset V × Finset V)) (S : Finset (Finset V)) :=
  A.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)

lemma sub_angles (A : Finset (Finset V × Finset V)) (S : Finset (Finset V)) :
    inside A S ⊆ A := filter_subset _ _

lemma mem_inside : (e,f) ∈ inside A S ↔ (e,f) ∈ A ∧ e ∈ S ∧ f ∈ S := mem_filter

lemma inside_size (a : Valid H A) (S : Finset (Finset V)) :
    #(inside A S) + #S ≤ #S * #S := by
  have d : Disjoint (inside A S) (S.image (fun x => (x,x))) := by
    apply disjoint_left.mpr
    intro p q r
    obtain ⟨e,_,rfl⟩ := mem_image.mp r
    exact (a.legal (mem_inside.mp q).1).2.2.1 rfl
  have t : inside A S ∪ S.image (fun x => (x,x)) ⊆ S ×ˢ S := by
    intro p m
    rcases mem_union.mp m with i|i
    · exact mem_product.mpr (mem_filter.mp i).2
    obtain ⟨e,j,rfl⟩ := mem_image.mp i
    exact mem_product.mpr ⟨j,j⟩
  have w := card_le_card t
  rw [card_union_of_disjoint d,card_image_of_injective _ (fun _ _ p => (Prod.mk.inj p).1),
    card_product] at w
  exact w

def Closed (H : Finset (Finset V)) (A : Finset (Finset V × Finset V))
    (S : Finset (Finset V)) : Prop :=
  ∀ ⦃e f g⦄, (e,f) ∈ inside A S → g ∈ H → Tri e f g → g ∈ S

lemma Closed.remove (a : Valid H A) (c : Closed H A S) :
    Valid H (A \ inside A S) where
  legal _ _ p := a.legal (mem_sdiff.mp p).1
  rev e f p := by
    obtain ⟨i,j⟩ := mem_sdiff.mp p
    refine mem_sdiff.mpr ⟨a.rev i,fun m => ?_⟩
    obtain ⟨_,u,v⟩ := mem_inside.mp m
    exact j (mem_inside.mpr ⟨i,v,u⟩)
  rot e f g p q t := by
    obtain ⟨i,j⟩ := mem_sdiff.mp p
    refine mem_sdiff.mpr ⟨a.rot i q t,fun m => ?_⟩
    have u := c m (a.legal i).1 t.rot
    exact j (mem_inside.mpr ⟨i,u,(mem_inside.mp m).2.1⟩)

#print axioms inside_size
#print axioms Closed.remove
end Bounds1178.Angles
