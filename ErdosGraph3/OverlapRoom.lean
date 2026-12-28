import ErdosGraph3.OverlapScale

/-!
# Capacity at the second scale

All constants in the argument are finite. The pair term allows K up to
N²/(1990656 p⁵ r²), hence N to any fixed power below one in the
logarithmically improved range, by choosing a suitable reserve.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

namespace LocalScale
variable {X p r K n : ℝ} {d t : ℕ} (h : LocalScale X p r K d)
include h

lemma point_cap (np : 0 < n) (b : X ≤ 6*p^2*n) :
    exp (8*(6*p)/n*(d:ℝ)) ≤ r := by
  rw [← Real.le_log_iff_exp_le h.rp,div_mul_eq_mul_div,div_le_iff₀ np]
  apply le_of_mul_le_mul_left _ (pow_pos h.pp 2)
  linarith only [h.point,mul_le_mul_of_nonneg_right b (log_nonneg h.reserve),
    mul_le_mul_of_nonneg_left h.degree (pow_pos h.pp 3).le]

lemma share_cap (b : X ≤ 6*p^2*n) : 9216*(6*p)*r^2*K ≤ n^2 := by
  apply le_of_mul_le_mul_left _ (pow_pos h.pp 4)
  linarith only [h.shared,pow_le_pow_left₀ h.xp.le b 2]

lemma test_count (un : n ≤ X) (np : 0 < n) (sz : 768*(t:ℝ) ≤ n) :
    budget n t ≤ exp (48*log X/16) := by
  have tX : (t:ℝ) ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have u : n+2+(t:ℝ) ≤ X^2 := by nlinarith [h.large]
  rw [show 48*log X/16 = log (X^3) by rw [Real.log_pow]; norm_num; ring,
    Real.exp_log (pow_pos h.xp 3)]
  exact (mul_le_mul tX u (by positivity) h.xp.le).trans_eq (by ring)

theorem capacity (b : X ≤ 6*p^2*n) (un : n ≤ X) (np : 0 < n)
    (sz : 768*(t:ℝ) ≤ n) : Capacity n (6*p) 2 r (48*log X) K d t := by
  obtain ⟨l,w⟩ := h.wide b
  have ap := h.ap
  have pp := h.pp
  have rp := h.rp
  have sp := h.step b
  have risk := h.risk b
  refine ⟨?_,by linarith [h.base],sp,w,risk,sz,h.share_cap b,h.test_count un np sz⟩
  refine ⟨h.reserve,ap,?_,by simpa using l,h.point_cap np b,by linarith only [risk,np],?_⟩
  · have ap' : 0 < 48*log X := by linarith
    linarith only [sp,mul_le_mul_of_nonneg_left
      (show r ≤ r^2 from le_self_pow₀ h.reserve (by decide)) (by positivity : 0 ≤ 48*log X*p)]
  · have e : 1*(n+1) ≤ X^3 := by
      have u : X^2 ≤ X^3 := pow_le_pow_right₀ (by linarith [h.large]) (by decide)
      nlinarith [h.large]
    rw [Nat.cast_one]
    refine e.trans ?_
    rw [← Real.log_le_iff_le_exp (pow_pos h.xp 3),Real.log_pow]
    norm_num
    linarith

end LocalScale

#print axioms LocalScale.capacity
end Bounds567.Packing
