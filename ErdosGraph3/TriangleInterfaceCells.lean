import ErdosGraph3.TriangleInterfaceBase

/-!
# Size bounds from singleton contacts

Project the entire independent neighbourhood assigned to
one legal contact. The singleton test confines every recovered
label to the original contact.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

variable (h : Rule G X H Y F)
include h

lemma Rule.cell_sub (a : x ∈ X) : cell F x ⊆ Y := h.subset (one G a)

lemma Rule.cell_ind (a : x ∈ X) : Hᶜ.IsClique (↑(cell F x) : Set W) :=
  h.independent (one G a)

lemma Rule.cell_sep (i : x ∈ X) (a : Legal G X A) (m : u ∈ cell F x)
    (j : u ∈ F A) : x ∈ A := by
  by_contra e
  exact disjoint_left.mp (h.separate (one G i) a (by simpa using e)) m j

lemma Rule.cells (a : x ∈ X) (b : y ∈ X) (e : x ≠ y) :
    Disjoint (cell F x) (cell F y) :=
  h.separate (one G a) (one G b) (by simpa using e)

lemma Rule.legal_size (g : Legal G X A) : #(F A) ≤ #A+1 := by
  obtain ⟨I,a,_,b,r⟩ := h.project (h.subset g) (h.independent g)
  have l : I ⊆ A := by
    intro x i
    obtain ⟨v,c,t⟩ := r x i {x} (one _ (a i)) (mem_singleton_self _)
    exact h.cell_sep (a i) g c t
  exact b.trans (Nat.add_le_add_right (card_le_card l) _)

theorem Rule.fibre (a : x ∈ X) : #(cell F x) ≤ 2 := by
  simpa using h.legal_size (one _ a)

lemma Rule.union_size (a : x ∈ doubles F X) (b : y ∈ doubles F X) (e : x ≠ y) :
    #(cell F x ∪ cell F y) = 4 := by
  rw [card_union_of_disjoint (h.cells (original a) (original b) e),size a,size b]

lemma Rule.pair_limit (a : x ∈ X) (b : y ∈ X) (g : ¬ G.Adj x y) : #(F {x,y}) ≤ 3 :=
  (h.legal_size (two a b g)).trans (Nat.add_le_add_right card_le_two _)

#print axioms Rule.legal_size
#print axioms Rule.fibre
#print axioms Rule.union_size
#print axioms Rule.pair_limit
end Bounds544.Interface
