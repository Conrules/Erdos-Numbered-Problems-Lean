import ErdosGraph3.RootedBase

/-!
# Assigning attached trees to their roots

Each added vertex inherits the label of its unique
earlier neighbour if present. Isolated components can
be assigned any core vertex. Thus different labels
never meet along an edge outside the core.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {k m n f a b d h r t N : ℕ} {e : V → W}

structure Labelling (G : SimpleGraph V) (A B : Finset V) (u : V → V) : Prop where
  root : ∀ x ∈ A, u x = x
  maps : ∀ x ∈ A ∪ B, u x ∈ A
  same : ∀ x ∈ B, ∀ y ∈ A ∪ B, G.Adj x y → u x = u y

lemma Labelling.extend {u : V → V} (g : Labelling G A B u)
    (a : x ∉ A ∪ B) (v : End G (A ∪ B) x) (p : A.Nonempty) :
    ∃ f, Labelling G A (insert x B) f := by
  have sel : ∃ i ∈ A, ∀ y ∈ A ∪ B, G.Adj x y → i = u y := by
    by_cases l : ∃ z ∈ A ∪ B, G.Adj x z
    · obtain ⟨z,t,h⟩ := l
      exact ⟨_,g.maps z t,fun y b e => congrArg u (v z t y b h e)⟩
    obtain ⟨i,j⟩ := p
    exact ⟨i,j,fun y b e => (l ⟨y,b,e⟩).elim⟩
  obtain ⟨i,j,d⟩ := sel
  let f (y : V) := if y = x then i else u y
  have w : f x = i := if_pos rfl
  have c (y : V) (b : y ∈ A ∪ B) : f y = u y := if_neg (fun l : y = x => a (l ▸ b))
  refine ⟨f,fun y b => (c y (mem_union_left _ b)).trans (g.root _ b),?_,?_⟩
  · rw [union_insert]
    intro y b
    rcases mem_insert.mp b with rfl|t
    · rwa [w]
    rw [c y t];exact g.maps y t
  rw [union_insert]
  intro y j₁ z j₂ e
  rcases mem_insert.mp j₁ with rfl|b <;> rcases mem_insert.mp j₂ with rfl|t
  · rfl
  · rw [w,c _ t];exact d _ t e
  · rw [c y (mem_union_right _ b),w];exact (d _ (mem_union_right _ b) e.symm).symm
  rw [c y (mem_union_right _ b),c _ t]
  exact g.same y b z t e

theorem Grows.label (g : Grows G A B) (a : Disjoint A B) (p : A.Nonempty) :
    ∃ u, Labelling G A B u := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|l
    · exact ⟨id,by simp,by simp,by simp⟩
    obtain ⟨x,i,v⟩ := g B Subset.rfl l
    have s : B.erase x ⊆ B := erase_subset _ _
    obtain ⟨u,h⟩ := ih _ (erase_ssubset i) (g.mono Subset.rfl s) (a.mono_right s)
    have b : x ∉ A ∪ B.erase x := by
      simp [show x ∉ A from fun z => disjoint_left.mp a z i]
    simpa only [insert_erase i] using h.extend b (v.mono (union_subset_union Subset.rfl s)) p

#print axioms Labelling.extend
#print axioms Grows.label
end Bounds545.Forest
