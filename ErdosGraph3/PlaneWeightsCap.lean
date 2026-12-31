import ErdosGraph3.PlaneWeightsExponent

/-!
# Choice of the cap

The square-root gain from the atom estimate translates
into a negative half logarithm of the mean in the cap.
The additive constant here is independent of the family.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

def target (x : ℝ) : ℝ := exp 1 * log x - log (log x+4)/2 + 13

lemma target_ge (p : 1 ≤ x) : 2 ≤ target x := by
  have r := log_nonneg p
  have h := log_le_sub_one_of_pos (show 0 < log x+4 by positivity)
  have b := mul_le_mul_of_nonneg_right (show 1 ≤ exp 1 by linarith [exp_one_gt_d9]) r
  unfold target
  linarith

lemma cap_bound (p : 1 ≤ x) (a : 0 ≤ β) (b : β ≤ 1/2)
    (e : k*β = log x+4) (c : (log x+4)*β ≤ 1/100) (h : target x ≤ H) :
    128*x*exp (1+k*β*exp (1+β)-k*β) ≤ exp H*exp (log (log x+4)/2) := by
  have r := log_nonneg p
  have g := upper_exponent (by positivity : 0 ≤ log x+4) a b c
  have u : 0 < x := by linarith
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right fixed_cost u.le) (exp_pos _).le) ?_
  nth_rw 1 [←exp_log u]
  rw [←exp_add,←exp_add,←exp_add]
  apply exp_le_exp.mpr
  unfold target at h
  linarith only [h,g]
#print axioms target_ge
#print axioms cap_bound
end Bounds1159.Greedy
