import ErdosGraph3.BicliqueLocalFibre

/-!
# Four-cycles versus edges outside the two stars

An ordinary edge outside the stars can be used once. An edge
completing the four-clique can be used twice.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

variable [Fintype V]

theorem budget (G : SimpleGraph V) (x y : V) :
    #(corners G x y) ≤ #(outside G x y) + #(fours G x y) := by
  have j : Set.MapsTo (fun p : V × V => s(p.1,p.2)) (corners G x y) (outside G x y) :=
    fun _ i => forget i
  have q : (outside G x y).filter (fun e => e ∈ fours G x y) = fours G x y := by
    ext e
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [card_eq_sum_card_fiberwise j]
  refine (sum_le_sum (fun e _ => fibre G x y e)).trans_eq ?_
  rw [sum_add_distrib,←sum_filter,q]
  simp

lemma outside_le (G : SimpleGraph V) (x y : V) : #(outside G x y) ≤ G.edgeSet.ncard :=
  (card_le_card (show outside G x y ⊆ G.edgeFinset from sdiff_subset)).trans_eq
    (G.edgeFinset_card.trans Nat.card_eq_fintype_card.symm)

lemma twice (G : SimpleGraph V) (x y : V) : #(corners G x y) ≤ 2*G.edgeSet.ncard := by
  have f : fours G x y ⊆ outside G x y := filter_subset _ _
  have j := card_le_card f
  have l := outside_le G x y
  have b := budget G x y
  omega

theorem penalty (h : G.Adj x y) : #(corners G x y) + G.degree x + G.degree y ≤
    G.edgeSet.ncard + 1 + #(fours G x y) := by
  have b := budget G x y
  have e := outside_count h
  omega
#print axioms budget
#print axioms twice
#print axioms penalty
end Bounds560.Local
