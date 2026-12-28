import ErdosGraph3.PackForty
import ErdosGraph3.PackFourth

/-!
# A logarithmic gain for hosts excluding K₄,₄

Use X = r^120 and a reciprocal density parameter p between r^40 and r^48.
This covers both the K₃,₃ and cube applications, including fixed constant
losses on the latter.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {r p X n : ℝ} {d : ℕ}

lemma root_window (one : 1 ≤ X) :
    ∃ r : ℝ, 1 ≤ r ∧ X = r^120 ∧ X^((1:ℝ)/3) = r^40 ∧ X^((2:ℝ)/5) = r^48 := by
  have xp : 0 < X := by linarith
  refine ⟨X^((1:ℝ)/120),Real.one_le_rpow one (by norm_num),?_,?_,?_⟩
  all_goals rw [← Real.rpow_mul_natCast xp.le]; norm_num

lemma window_small (one : 1 ≤ r) (small : r ≤ 65536) (pp : 0 < p)
    (hd : 256*(d:ℝ) ≤ p * log r) : 16*(d:ℝ) ≤ p := by
  have rp : 0 < r := by linarith
  have e := log_le_log rp (show r ≤ 2^16 by norm_num; exact small)
  rw [log_pow] at e
  norm_num at e
  have lg : log r ≤ 16 := by linarith [log_two]
  linarith only [hd,mul_le_mul_of_nonneg_left lg pp.le]

lemma window_entropy (large : 65536 ≤ r) : 24*log (r^120) ≤ r := by
  have rp : 0 < r := by linarith
  have u := log_le_sub_one_of_pos (div_pos rp (by norm_num : (0:ℝ) < 2^13))
  rw [log_div rp.ne' (by norm_num),log_pow] at u
  rw [log_pow]
  norm_num at u ⊢
  linarith [log_two]

structure Window (X p r : ℝ) : Prop where
  eq : X = r^120
  large : 65536 ≤ r
  lower : r^40 ≤ p
  upper : p ≤ r^48

namespace Window
variable (h : Window X p r)
include h

lemma one : 1 ≤ r := by linarith [h.large]
lemma rp : 0 < r := by linarith [h.large]
lemma xp : 0 < X := by rw [h.eq]; exact pow_pos h.rp _
lemma pp : 0 < p := (pow_pos h.rp 40).trans_le h.lower

lemma lim : 128*r^2 ≤ p := by
  have f : 128 ≤ r^38 := by linarith [h.large,le_self_pow₀ h.one (by decide : 38 ≠ 0)]
  linarith only [h.lower,mul_le_mul_of_nonneg_right f (sq_nonneg r)]

lemma range (hd : 256*(d:ℝ) ≤ p*log r) : Range X p r d := by
  have z : 2 ≤ X := by
    rw [h.eq]
    linarith [h.large,le_self_pow₀ h.one (by decide : 120 ≠ 0)]
  exact ⟨z,by linarith [h.large],h.lim,by rw [h.eq]; exact window_entropy h.large,
    by linarith [Nat.cast_nonneg (α := ℝ) d]⟩

lemma sqrt : √X = r^60 := by
  rw [h.eq,show (120:ℕ) = 60*2 by decide,pow_mul]
  exact Real.sqrt_sq (pow_pos h.rp _).le

lemma walks (big : X ≤ 2*n) : p*r^5*(40*√X) ≤ n := by
  have rp := h.rp
  rw [h.sqrt]
  have e : 80 ≤ r^7 := by linarith [h.large,le_self_pow₀ h.one (by decide : 7 ≠ 0)]
  rw [h.eq] at big
  linarith only [big,mul_le_mul_of_nonneg_left e (pow_pos rp 113).le,
    mul_le_mul_of_nonneg_right h.upper (pow_pos rp 65).le]

lemma spread (big : X ≤ 2*n) : (4*X/p)^2 ≤ n * (40*√X) := by
  have rp := h.rp
  have xp := h.xp
  have pp := h.pp
  have u : 4*X/p ≤ 4*r^80 := by
    rw [div_le_iff₀ pp,h.eq]
    linarith only [mul_le_mul_of_nonneg_left h.lower (pow_pos rp 80).le]
  rw [h.sqrt]
  rw [h.eq] at big
  refine (pow_le_pow_left₀ (by positivity) u 2).trans ?_
  linarith only [mul_le_mul_of_nonneg_right big (pow_pos rp 60).le,
    pow_le_pow_right₀ h.one (by decide : 160 ≤ 180),pow_pos rp 180]

lemma fourth : X ≤ (4*X/p)^4 := by
  have rp := h.rp
  have pp := h.pp
  have u : r^72 ≤ 4*X/p := by
    rw [le_div_iff₀ pp,h.eq]
    linarith only [mul_le_mul_of_nonneg_left h.upper (pow_pos rp 72).le,pow_pos rp 120]
  refine le_trans ?_ (pow_le_pow_left₀ (pow_pos rp _).le u 4)
  rw [← pow_mul,h.eq]
  exact pow_le_pow_right₀ h.one (by decide)

end Window

#print axioms Window.range
#print axioms Window.walks
#print axioms Window.spread
#print axioms Window.fourth
end Bounds567.Packing
