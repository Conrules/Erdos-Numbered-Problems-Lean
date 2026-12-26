import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Explicit decay and moment estimates for the odd cycle bound

Here p is the amplitude decay per step. For k ≥ 14 and L = 7(2^k+1)
the small parity term costs at most 1/50 of the largest squared
amplitude. The estimate for k < 14 will use just the number of vertices.
-/

namespace Bounds609
noncomputable section
open Real

def decay (k : ℕ) : ℝ := 1 - 1 / (32 * k)

variable {k N L : ℕ}

theorem decay_range (hk : 14 ≤ k) : 0 < decay k ∧ decay k ≤ 1 := by
  have hk' : (14:ℝ) ≤ k := by exact_mod_cast hk
  have h : (0:ℝ) < k := by linarith
  unfold decay
  constructor
  · rw [sub_pos,div_lt_one (by positivity)]
    linarith
  · exact sub_le_self _ (by positivity)

/-- The cost multiplier is at most 1/(15.9k). -/
theorem decay_beta (hk : 14 ≤ k) :
    0 ≤ (1 - decay k ^ 2) / decay k ∧
    (1 - decay k ^ 2) / decay k ≤ 10 / (159*k) := by
  have hk' : (14:ℝ) ≤ k := by exact_mod_cast hk
  have h : (0:ℝ) < k := by linarith
  obtain ⟨hp,hq⟩ := decay_range hk
  constructor
  · exact div_nonneg (by nlinarith) hp.le
  rw [div_le_div_iff₀ hp (by positivity)]
  unfold decay
  field_simp
  nlinarith

/-- A bound for log N where N is the first order beyond the binary cutoff. -/
theorem log_order (hk : 14 ≤ k) (hN : N = 2^k+1) : log N ≤ 0.694*k := by
  have hu : (14:ℝ) ≤ k := by exact_mod_cast hk
  have h : (16384:ℝ) ≤ 2 ^ k :=
    le_trans (by norm_num : (16384:ℝ) ≤ 2^14)
      (pow_le_pow_right₀ (by norm_num) hk)
  have ha : (N:ℝ) = 2^k * (1 + 1 / (2:ℝ)^k) := by
    rw [hN]
    push_cast
    field_simp
  have hb := log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/(2:ℝ)^k)
  have hc : 1/(2:ℝ)^k ≤ 1/16384 := one_div_le_one_div_of_le (by norm_num) h
  rw [ha,log_mul (by positivity) (by positivity),log_pow]
  nlinarith [log_two_lt_d9]

theorem budget_fit (hk : 14 ≤ k) (hN : N = 2^k+1) :
    (N:ℝ) * (8 * exp (5/8))^k < exp (681/200*k) := by
  have hn : (0:ℝ) < N := by rw [hN]; positivity
  have hu : (14:ℝ) ≤ k := by exact_mod_cast hk
  rw [← log_lt_iff_lt_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_mul (by norm_num) (by positivity),log_exp,show (8:ℝ) = 2^3 by norm_num,log_pow]
  push_cast
  nlinarith [log_order hk hN,log_two_lt_d9]

theorem parity_fit (hk : 14 ≤ k) (hN : N = 2^k+1) (hl : L = 7*N) :
    2 * decay k ^ (64*k^2) * (L:ℝ)^2 ≤ 1/50 := by
  have hn : (0:ℝ) < N := by rw [hN]; positivity
  have hu : (14:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0:ℝ) < k := by linarith
  have hp := (decay_range hk).1
  have hq : decay k ^ (64*k^2) ≤ exp (-(2*(k:ℝ))) := by
    have h : decay k ≤ exp (-(1/(32*(k:ℝ)))) := by
      unfold decay
      linarith [add_one_le_exp (-(1/(32*(k:ℝ))))]
    refine (pow_le_pow_left₀ hp.le h _).trans_eq ?_
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have hlog : log 4900 ≤ 8.52 := by
    have he : (4900:ℝ) ≤ exp 8 * exp 0.52 := by
      have h1 : 2.718 ^ 8 ≤ exp 8 := by
        have hx : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
        rw [hx]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      have h2 : 1.655 ≤ exp 0.52 := by
        linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.52)]
      exact le_trans (by norm_num : (4900:ℝ) ≤ 2.718^8 * 1.655)
        (mul_le_mul h1 h2 (by norm_num) (by positivity))
    rw [Real.log_le_iff_le_exp (by norm_num), show (8.52:ℝ) = 8+0.52 by norm_num,exp_add]
    exact he
  have hfit : 4900 * (N:ℝ)^2 ≤ exp (2*k) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [log_order hk hN]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg (L:ℝ))).trans ?_
  rw [hl,exp_neg]
  push_cast
  field_simp
  linarith

end
end Bounds609
