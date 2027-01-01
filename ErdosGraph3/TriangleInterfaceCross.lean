import ErdosGraph3.TriangleInterfaceHidden

/-!
# Contacts between doubled labels

Each pair of doubled labels supports a crossing edge in
the new graph, regardless of adjacency in the original.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

lemma dual_one (b : G.IsClique (A : Set V)) : Limited Gᶜ A 1 := by
  intro T p c
  exact card_le_one.mpr fun _ i _ j =>
    Classical.byContradiction fun e => (c i j e).2 (b (p i) (p j) e)

lemma sees_two (c : Limited Hᶜ P 2) (a : T ⊆ P) (b : Hᶜ.IsClique (T : Set W))
    (t : #T = 2) (j : v ∈ P) (k : v ∉ T) : ∃ w ∈ T, H.Adj v w := by
  by_contra! p
  have h : Hᶜ.IsClique (↑(insert v T) : Set W) := by
    rw [coe_insert]
    exact b.insert fun y i e => ⟨e,p y i⟩
  have z := c (insert_subset j a) h
  rw [card_insert_of_notMem k,t] at z
  omega

variable (h : Rule G X H Y F)
include h

theorem Rule.cross (a : x ∈ doubles F X) (b : y ∈ doubles F X) (e : x ≠ y) :
    ∃ u ∈ cell F x, ∃ v ∈ cell F y, H.Adj u v := by
  by_contra! t
  have p := original a
  have q := original b
  let I : Finset V := {x,y}
  have l : I ⊆ X := insert_subset p (singleton_subset_iff.mpr q)
  have w := h.restrict (h.all l) (h.indexed l)
    (show Limited Gᶜ I 2 from fun T i _ => (card_le_card i).trans card_le_two)
  have k : I.biUnion (cell F) = cell F x ∪ cell F y := by simp [I]
  rw [k] at w
  have j := h.cell_ind p
  have r := h.cell_ind q
  have s : Hᶜ.IsClique (↑(cell F x ∪ cell F y) : Set W) := by
    intro u i v g z
    rcases mem_union.mp i with i|i <;> rcases mem_union.mp g with g|g
    · exact j i g z
    · exact ⟨z,t u i v g⟩
    · exact ⟨z,fun m => t v g u i m.symm⟩
    exact r i g z
  have z := w Subset.rfl s
  rw [h.union_size a b e] at z
  omega

#print axioms dual_one
#print axioms sees_two
#print axioms Rule.cross
end Bounds544.Interface
