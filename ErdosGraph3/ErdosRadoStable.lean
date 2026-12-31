import ErdosGraph3.ErdosRadoFiber

/-!
# Maintaining the end-homogeneity invariant

For each r-set in the chosen part, all later extensions have the
same colour. The reference vertex can be any member of the tail.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

variable {V : Type} [LinearOrder V] {S T U P E : Finset V}
  {x y z : V} {i j k m n r : ℕ} {c : Finset V → Bool}

structure Stable (r : ℕ) (c : Finset V → Bool) (S T : Finset V) : Prop where
  order : ∀ x ∈ S, ∀ y ∈ T, x < y
  same : ∀ E ⊆ S, #E = r → ∀ y ∈ S ∪ T, (∀ a ∈ E, a < y) →
    ∀ z ∈ T, c (insert y E) = c (insert z E)

lemma Stable.fresh (w : Stable r c S T) (i : x ∈ T) : x ∉ S :=
  fun h => (lt_irrefl x) (w.order x h x i)

lemma Stable.advance (w : Stable (r+1) c S T) (i : x ∈ T)
    (l : ∀ y ∈ U, x < y) (j : U ⊆ T)
    (g : ∀ E ⊆ S, #E = r → ∀ y ∈ U, ∀ z ∈ U,
      c (insert y (insert x E)) = c (insert z (insert x E))) :
    Stable (r+1) c (insert x S) U := by
  constructor
  · intro a h y u
    rcases mem_insert.mp h with rfl|v
    · exact l y u
    exact w.order a v y (j u)
  intro E u v y t p z b
  by_cases a : x ∈ E
  · have o : y ∈ U := by
      rcases mem_union.mp t with e|e
      · rcases mem_insert.mp e with rfl|e
        · exact ((lt_irrefl _) (p _ a)).elim
        exact (lt_asymm (p x a) (w.order y e x i)).elim
      exact e
    have d : E.erase x ⊆ S := by
      intro y h
      obtain ⟨f,k⟩ := mem_erase.mp h
      exact (mem_insert.mp (u k)).resolve_left f
    have q := g (E.erase x) d (by rw [card_erase_of_mem a,v,Nat.add_sub_cancel]) y o z b
    rwa [insert_erase a] at q
  have d : E ⊆ S := by
    intro y h
    exact (mem_insert.mp (u h)).resolve_left (fun e => a (e ▸ h))
  have h : insert x S ∪ U ⊆ S ∪ T := union_subset
    (insert_subset (mem_union_right _ i) subset_union_left) (j.trans subset_union_right)
  exact w.same E d v y (h t) p z (j b)

#print axioms Stable.advance
end Bounds562.Rado
