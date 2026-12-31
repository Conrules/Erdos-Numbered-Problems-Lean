import ErdosGraph3.ErdosRadoSum
import ErdosGraph3.HyperRamseyGraph

/-!
# Explicit recursive upper bounds for all uniformities

Use a single binomial coefficient as exponent. A separate version
needs only the final term of the sum times two, and is slightly
sharper once the target is at least two above the uniformity.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

open Filter Real Topology
variable {i j k m n r : ℕ} {x y a b d : ℝ}

theorem binomial (p : 0 < r) (h : r < k) :
    R (r+1) (k+1) ≤ 2^((R r k).choose r) :=
  (recursion p k).trans (sum_bound p (h.trans_le (size_le r k)))

theorem shorter (p : 0 < r) (h : r+2 ≤ k) :
    R (r+1) (k+1) ≤ 2^((R r k-1).choose r + 1) := by
  have g := h.trans (size_le r k)
  have l := last_term p (show r+1 ≤ R r k-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ R r k)] at l
  exact (recursion p k).trans l

theorem graph (k : ℕ) : R 2 (k+1) ≤ 4^k := by
  rw [graph_eq _ (Nat.succ_pos k)]
  refine (RamseyGaps.R_choose k k).trans ((Nat.choose_le_two_pow _ _).trans ?_)
  rw [←two_mul,pow_mul,show (2:ℕ)^2 = 4 by decide]

theorem triple (h : 3 ≤ k) :
    R 3 (k+1) ≤ (2:ℕ)^((RamseyGaps.diag k).choose 2) := by
  rw [←graph_eq _ (by omega)]
  exact binomial (by decide) h

theorem log_bound (p : 0 < r) (h : r < k) :
    log (R (r+1) (k+1)) ≤ (R r k:ℝ)^r := by
  have u := (Nat.succ_pos k).trans_le (size_le (r+1) (k+1))
  have z : (R (r+1) (k+1):ℝ) ≤ (2:ℝ)^((R r k).choose r) := by
    exact_mod_cast binomial p h
  have g := log_le_log (by positivity) z
  rw [log_pow] at g
  have y : (((R r k).choose r):ℝ) ≤ (R r k:ℝ)^r := by
    exact_mod_cast Nat.choose_le_pow _ _
  exact g.trans ((mul_le_of_le_one_right (by positivity)
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans y)

#print axioms binomial
#print axioms shorter
#print axioms graph
#print axioms triple
#print axioms log_bound
end Bounds562.Rado
