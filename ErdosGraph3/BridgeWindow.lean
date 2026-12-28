import ErdosGraph3.BridgeCover

/-!
# The window above the ordinary greedy bound

Use X = r^128. Work only when log r exceeds 128. The interval between
the greedy and the improved estimates keeps d between r^50 and r^52.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical


structure BridgeRange (X r : ℝ) (d : ℕ) : Prop where
  size : X = r^128
  reserve : 1 ≤ r
  high : 128 ≤ log r
  bottom : X^2 ≤ 2916*(d:ℝ)^5
  top : 16384^2*(d:ℝ)^5 ≤ (X*log r)^2

namespace BridgeRange
variable {X r p F : ℝ} {d : ℕ} (h : BridgeRange X r d)
include h

lemma rp : 0 < r := one_pos.trans_le h.reserve
lemma xp : 0 < X := by rw [h.size]; exact pow_pos h.rp _
lemma dp : 0 < (d:ℝ) := by
  by_contra! e
  have eq := e.antisymm (Nat.cast_nonneg _)
  have z := h.bottom
  rw [eq] at z
  nlinarith [h.xp]
lemma lp : 0 < log r := by linarith [h.high]

lemma huge : 2^40 ≤ r := by
  rw [← log_le_log_iff (by norm_num) h.rp,log_pow]
  norm_num
  linarith only [log_two,h.high]

lemma large : 1990656 ≤ r := by linarith only [h.huge]

lemma entropy : 48*log X ≤ r := by
  rw [h.size]
  exact reserve_entropy (by decide) (by norm_num; linarith only [h.huge])

lemma lower : r^50 ≤ (d:ℝ) := by
  have rp := h.rp
  have e : 2916 ≤ r^6 := by
    linarith only [h.large,le_self_pow₀ h.reserve (by decide : 6 ≠ 0)]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) h.dp.le
  have b := h.bottom
  rw [h.size] at b
  linarith only [mul_le_mul_of_nonneg_right e (pow_pos rp 250).le,b]

lemma upper : (d:ℝ) ≤ r^52 := by
  have rp := h.rp
  have xp := h.xp
  have a : X*log r ≤ X*r := mul_le_mul_of_nonneg_left
    (by linarith [log_le_sub_one_of_pos rp]) xp.le
  have u := pow_le_pow_left₀ (mul_pos xp h.lp).le a 2
  have t := h.top
  rw [h.size] at u t
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (pow_pos rp 52).le
  linarith only [t,u,pow_le_pow_right₀ h.reserve (by decide : 258 ≤ 260),
    pow_pos h.dp 5]

end BridgeRange

#print axioms BridgeRange.entropy
#print axioms BridgeRange.lower
#print axioms BridgeRange.upper
end Bounds567.Packing
