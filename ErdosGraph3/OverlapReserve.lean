import ErdosGraph3.OverlapH5
import ErdosGraph3.PackForty

/-!
# Choosing the polynomial reserve

Take r = X^(1/k). For moderately small r the original greedy estimate
suffices. For large r the entropy cost is bounded by r and the reserve
is strong enough to absorb all numerical factors.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {X p r K L : ℝ} {k d : ℕ}

def factor (k : ℕ) := 1152*(k:ℝ)*(1+log k)

lemma factor_pos (hk : 32 ≤ k) : 0 < factor k := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have := log_nonneg a
  unfold factor
  positivity

lemma reserve_root (one : 1 ≤ X) (hk : 32 ≤ k) :
    ∃ r : ℝ, 1 ≤ r ∧ X = r^k := by
  have xp : 0 < X := by linarith
  have kp : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨X^((1:ℝ)/k),Real.one_le_rpow one (by positivity),?_⟩
  rw [← Real.rpow_mul_natCast xp.le,div_mul_cancel₀ _ kp,Real.rpow_one]

lemma reserve_log (hk : 32 ≤ k) (one : 1 ≤ r) (small : r ≤ 2^24 * (k:ℝ)^2) :
    54*log (r^k) ≤ factor k := by
  have rp : 0 < r := by linarith
  have ka : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kp : (0:ℝ) < k := by linarith
  have lg := log_le_log rp small
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at lg
  norm_num at lg
  rw [log_pow,factor]
  have u : 54*log r ≤ 1152*(1+log k) := by linarith only [lg,log_two,log_nonneg ka]
  linarith only [mul_le_mul_of_nonneg_left u kp.le]

lemma reserve_entropy (hk : 32 ≤ k) (large : 2^24 * (k:ℝ)^2 ≤ r) :
    48*log (r^k) ≤ r := by
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kp' : (0:ℝ) < k := by linarith
  have rp : 0 < r := lt_of_lt_of_le (by positivity) large
  have u := log_le_sub_one_of_pos (sqrt_pos_of_pos rp)
  rw [log_sqrt rp.le] at u
  have e : 96*(k:ℝ) ≤ √r := by nlinarith [sq_sqrt rp.le,sqrt_nonneg r]
  rw [log_pow]
  linarith only [mul_le_mul_of_nonneg_left u kp'.le,
    mul_le_mul_of_nonneg_right e (sqrt_nonneg r),sq_sqrt rp.le,kp']

#print axioms reserve_root
#print axioms reserve_log
#print axioms reserve_entropy
end Bounds567.Packing
