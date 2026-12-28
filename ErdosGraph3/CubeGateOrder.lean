import ErdosGraph3.CubeGateCount
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.Rev

/-!
# The transitive tournament gives the middle layer in dimension n-1

Opposite positions in the order contribute the two summands in
Pascal's identity. This gives a simple formula in all dimensions
n ≥ 2, with both the threshold graph and its edge complement
square-free and invariant under permutations on either side.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {n : ℕ}

theorem middle_pascal (hn : 2 ≤ n) :
    (n-2).choose (n/2-1) + (n-2).choose (n/2) = (n-1).choose ((n-1)/2) := by
  have t := Nat.choose_succ_succ' (n-2) (n/2-1)
  rw [show n-2+1 = n-1 by omega,show n/2-1+1 = n/2 by omega] at t
  rw [← t]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem middle_pair (hn : 2 ≤ n) (r s : ℕ) (e : r+s = n-1) :
    (n-2).choose (middle n r-1) + (n-2).choose (middle n s-1) =
      (n-1).choose ((n-1)/2) := by
  rw [← middle_pascal hn]
  by_cases h : n % 2 = 1
  · have u : (n-2).choose (n/2-1) = (n-2).choose (n/2) :=
      Nat.choose_symm_of_eq_add (by omega)
    unfold middle
    split_ifs <;> simp [u]
  · unfold middle
    split_ifs <;> first | omega | simp [add_comm]

namespace Tournament

theorem out_ordered (i : Fin n) : ((ordered (Fin n)).out i).card = n-1-i.val := by
  have e : (ordered (Fin n)).out i = Ioi i := by ext; simp [ordered]
  rw [e,Fin.card_Ioi]

theorem bonus_rev (hn : 2 ≤ n) (i : Fin n) :
    (ordered (Fin n)).bonus i + (ordered (Fin n)).bonus i.rev =
      (n-1).choose ((n-1)/2) := by
  simp only [bonus,target,Fintype.card_fin,out_ordered,Fin.val_rev]
  exact middle_pair hn _ _ (by omega)

theorem bonus_ordered (hn : 2 ≤ n) :
    2 * (∑ i, (ordered (Fin n)).bonus i) = n * (n-1).choose ((n-1)/2) := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => bonus_rev hn i)
  have r : (∑ i : Fin n, (ordered (Fin n)).bonus i.rev) = ∑ i, (ordered (Fin n)).bonus i :=
    Equiv.sum_comp Fin.revPerm _
  rw [sum_add_distrib,r,← two_mul,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact h

theorem count_ordered (hn : 2 ≤ n) :
    2 * (ordered (Fin n)).graph.edgeSet.ncard =
      n * (2^(n-1) + (n-1).choose ((n-1)/2)) := by
  have z := (ordered (Fin n)).count hn
  have e : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [e] at z
  rw [Nat.mul_add,← bonus_ordered hn]
  nlinarith only [z]

theorem graph_ordered (n : ℕ) : OrderedRule (ordered (Fin n)).graph := by
  rw [OrderedRule,rule,ordered_optimal]
  exact parity_side _ _ _

theorem complement_ordered (n : ℕ) :
    ¬cycleGraph 4 ⊑ (cube n \ (ordered (Fin n)).graph) := by
  let A := ordered (Fin n)
  have r : edgeRule (cube n \ A.graph) = parityCut univ A.target 1 := by
    funext i x
    have b : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
    apply b
    rw [edge_iff,sdiff_adj,parity_opposite,← ordered_optimal,← rule]
    rw [Ne,edge_iff]
    exact and_iff_right (cube_adj_iff.mpr ⟨i,rfl⟩)
  apply (squareFree_iff (sdiff_le : cube n \ A.graph ≤ cube n)).mp
  rw [r]
  exact parity_free _ _ (by decide)

end Tournament

#print axioms Tournament.count_ordered
#print axioms Tournament.graph_ordered
#print axioms Tournament.complement_ordered
end Bounds86
