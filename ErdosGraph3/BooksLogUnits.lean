import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Logarithmic scales for the gap results
-/

noncomputable section
namespace Bounds600
open Real Filter
variable {a : ℝ} {m n : ℕ}

def unitLog (a : ℝ) (n : ℕ) : ℝ := ((log n)^a)⁻¹

theorem unit_nonneg (a : ℝ) (n : ℕ) : 0 ≤ unitLog a n := by
  have p : 0 ≤ log n := by
    cases n with
    | zero => simp
    | succ n => exact log_nonneg (by exact_mod_cast (show 1 ≤ n+1 by omega))
  exact inv_nonneg.mpr (Real.rpow_nonneg p _)

theorem unit_pos (a : ℝ) (hm : 1 < m) : 0 < unitLog a m :=
  inv_pos.mpr (rpow_pos_of_pos (log_pos (by exact_mod_cast hm)) _)

theorem unit_decreases (ha : 0 < a) (hm : 1 < m) (le : m ≤ n) :
    unitLog a n ≤ unitLog a m := by
  have pm : (1:ℝ) < m := by exact_mod_cast hm
  rw [unitLog,unitLog,← one_div,← one_div]
  exact one_div_le_one_div_of_le (rpow_pos_of_pos (log_pos pm) a)
    (rpow_le_rpow (log_pos pm).le
      (log_le_log (zero_lt_one.trans pm) (by exact_mod_cast le)) ha.le)

theorem log_series (ha : 1 < a) :
    Summable (fun n : ℕ => unitLog a n / n) := by
  have pa := zero_lt_one.trans ha
  refine (summable_condensed_iff_of_eventually_nonneg ?_ ?_).mp ?_
  · exact Eventually.of_forall fun n => div_nonneg (unit_nonneg a n) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div₀ (unit_nonneg _ _) (unit_decreases pa hn (Nat.le_succ _))
      (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast Nat.le_succ n)
  · have h := (Real.summable_nat_rpow_inv.mpr ha).mul_right ((log 2)^a)⁻¹
    refine h.congr ?_
    intro k
    unfold unitLog
    push_cast
    rw [mul_div_cancel₀ _ (by positivity),log_pow,
      Real.mul_rpow (Nat.cast_nonneg _) (log_pos one_lt_two).le, mul_inv]

theorem width_increases (hm : 1 < m) (big : a ≤ log m) (le : m ≤ n) :
    (m:ℝ)*unitLog a m ≤ n*unitLog a n := by
  have p : (1:ℝ) < m := by exact_mod_cast hm
  have l : (m:ℝ) ≤ n := by exact_mod_cast le
  have pm := zero_lt_one.trans p
  have pn := pm.trans_le l
  have lm := log_pos p
  have ln := log_pos (p.trans_le l)
  have z := log_le_sub_one_of_pos (div_pos ln lm)
  rw [log_div ln.ne' lm.ne'] at z
  have y := mul_le_mul_of_nonneg_left z lm.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ lm.ne'] at y
  have diff := sub_nonneg.mpr (log_le_log lm (log_le_log pm l))
  apply (Real.log_le_log_iff (mul_pos pm (unit_pos a hm)) (mul_pos pn (unit_pos a (hm.trans_le le)))).mp
  unfold unitLog
  rw [log_mul pm.ne' (by positivity),log_mul pn.ne' (by positivity),
      log_inv,log_inv,log_rpow lm,log_rpow ln]
  linarith only [y,mul_le_mul_of_nonneg_right big diff]

theorem width_large (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (n:ℝ)*unitLog a n := by
  have h := (isLittleO_log_rpow_rpow_atTop a (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 1] with n b hn
  have l : 0 < log n := log_pos (by exact_mod_cast hn)
  have y := rpow_pos_of_pos l a
  simp only [rpow_one,Real.norm_of_nonneg y.le,Real.norm_of_nonneg (Nat.cast_nonneg n)] at b
  rw [unitLog,← div_eq_mul_inv,le_div_iff₀ y]
  linarith only [b]

theorem unit_small (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, unitLog a n ≤ 1/4 := by
  have h := (tendsto_rpow_atTop ha).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually_ge_atTop 4] with n hn
  have y : 4 ≤ (log n)^a := hn
  rw [unitLog,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) y

end Bounds600
