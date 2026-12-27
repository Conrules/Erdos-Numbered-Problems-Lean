import ErdosGraph3.LineCalibrate

/-!
# Amplifying the ratio in blocks

Each block of L even-moment steps gains a factor at least two
over the baseline 16^(-L). The length 2j will be either k or
k+1, accounting for the factor of four in the comparison.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

/-- The time window contains b blocks of length L. -/
structure Growth (j L b : ℕ) : Prop where
  start : 5 ≤ j
  positive : 1 ≤ L
  fits : L*b ≤ j
  large : 32*L ≤ 2^b

namespace Growth
variable {j L b : ℕ} (g : Growth j L b)
include g

theorem le_time : L ≤ j := by
  have h : 1 ≤ b := by
    by_contra! t
    have e : b = 0 := by omega
    have n := g.large
    rw [e,pow_zero] at n
    have := g.positive
    omega
  exact (Nat.le_mul_of_pos_right L h).trans g.fits

theorem allowable : 24*(L:ℝ) ≤ 4^j :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g.le_time) (by norm_num)).trans
    (time_allows j g.start)

theorem factor :
    32*(L:ℝ) ≤ (16:ℝ)^j * (((1+1/(L:ℝ))/16)^j) := by
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr g.positive
  have hr : 0 ≤ 1/(L:ℝ) := by positivity
  have a : (2:ℝ) ≤ (1+1/(L:ℝ))^L := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(L:ℝ) by linarith only [hr]) L
    rw [mul_one_div,div_self hp.ne'] at h
    linarith only [h]
  have e : 32*(L:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast g.large
  rw [← mul_pow,show 16*((1+1/(L:ℝ))/16) = 1+1/(L:ℝ) by ring]
  refine e.trans ((pow_le_pow_left₀ (by norm_num) a b).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hr]) g.fits

end Growth

theorem parity_factor {j k i : ℕ} (hi : 2*j=k+i) (he : i ≤ 1) :
    (16:ℝ)^j * (1/4)^k ≤ 4 := by
  have e : (16:ℝ)^j = (4:ℝ)^(k+i) := by
    rw [← hi,pow_mul]; norm_num
  rw [e,pow_add,mul_right_comm,← mul_pow]
  norm_num
  simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) he

#print axioms Growth.allowable
#print axioms Growth.factor
#print axioms parity_factor
end Bounds934
