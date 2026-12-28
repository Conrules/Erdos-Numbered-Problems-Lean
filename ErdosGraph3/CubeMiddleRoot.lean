import ErdosGraph3.CubeGateOrder
import Mathlib.Data.Nat.Choose.Central

/-!
# The ordered square-root loss is necessary

The middle-layer formula for the transitive threshold graph
gives an explicit lower bound without a Stirling approximation.
Its density is at least 1/2 + 1/(2√(2n)), so the square-root
order of the correction in CubeOrdered cannot be reduced.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

theorem central_lower (k : ℕ) (p : 1 ≤ k) :
    (4^k)^2 ≤ 4*k*(Nat.centralBinom k)^2 := by
  induction k, p using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    apply (Nat.mul_le_mul_left_iff (show 0 < k+1 by omega)).mp
    calc
      _ = 16*(k+1)*(4^k)^2 := by rw [pow_succ 4]; ring
      _ ≤ 16*(k+1)*(4*k*(Nat.centralBinom k)^2) := Nat.mul_le_mul_left _ ih
      _ ≤ 4*(2*(2*k+1)*Nat.centralBinom k)^2 := by
        nlinarith only [Nat.zero_le ((Nat.centralBinom k)^2)]
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ]; ring

theorem middle_lower (n : ℕ) (p : 2 ≤ n) :
    (2^(n-1))^2 ≤ 2*n*((n-1).choose ((n-1)/2))^2 := by
  have v := central_lower (n/2) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose,show 4^(n/2) = 2^(2*(n/2)) by rw [pow_mul]; rfl] at v
  by_cases b : n%2 = 0
  · have t : n.choose (n/2) = 2*(n-1).choose ((n-1)/2) := by
      have e := Nat.choose_succ_succ' (n-1) (n/2-1)
      have z : (n-1).choose (n/2) = (n-1).choose ((n-1)/2) :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [show n-1+1 = n by omega,show n/2-1+1 = n/2 by omega,
        show n/2-1 = (n-1)/2 by omega,z,← two_mul] at e
      exact e
    rw [show 2*(n/2) = n by omega,t,show 4*(n/2) = 2*n by omega,
      show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at v
    nlinarith only [v]
  · rw [show 2*(n/2) = n-1 by omega,show n/2 = (n-1)/2 by omega] at v
    exact v.trans (Nat.mul_le_mul_right _ (by omega))

theorem middle_sqrt (n : ℕ) (p : 2 ≤ n) :
    Real.sqrt (n/2) * 2^(n-1) ≤ (n : ℝ) * (n-1).choose ((n-1)/2) := by
  have e : ((2 : ℝ)^(n-1))^2 ≤ 2*n*((n-1).choose ((n-1)/2) : ℝ)^2 := by
    exact_mod_cast middle_lower n p
  have v : (Real.sqrt (n/2) * 2^(n-1))^2 ≤
      ((n : ℝ) * (n-1).choose ((n-1)/2))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)]
  exact le_of_sq_le_sq v (by positivity)

open SimpleGraph

theorem erdos_86_ordered_lower {n : ℕ} (hn : 2 ≤ n) :
    ∃ H : Graph n, H ≤ cube n ∧ OrderedRule H ∧ ¬cycleGraph 4 ⊑ H ∧
      ¬cycleGraph 4 ⊑ (cube n \ H) ∧
      2 * H.edgeSet.ncard = n * (2^(n-1) + (n-1).choose ((n-1)/2)) ∧
      ((n : ℝ) + Real.sqrt (n/2)) * 2^n ≤ 4 * H.edgeSet.ncard := by
  let T := Tournament.ordered (Fin n)
  refine ⟨T.graph,T.sub,Tournament.graph_ordered _,T.free,Tournament.complement_ordered _,
    Tournament.count_ordered hn,?_⟩
  have e : (2 : ℝ)*T.graph.edgeSet.ncard =
      (n : ℝ) * (2^(n-1) + (n-1).choose ((n-1)/2)) := by
    exact_mod_cast Tournament.count_ordered hn
  have z : (2 : ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [z]
  linarith only [middle_sqrt n hn,e]

#print axioms central_lower
#print axioms middle_lower
#print axioms erdos_86_ordered_lower
end Bounds86
