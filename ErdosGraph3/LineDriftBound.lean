import ErdosGraph3.LineTipDrift

/-!
# A second moment bound on the tip disagreement

Control the squared error on S using the weighted noise estimate,
then bound the excess density by the uniform range of the drift.
All estimates in this module keep the parameter r free.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} (B : Screen C r)

theorem bounded_sum {n x z a m r : ℝ}
    (hr : 0 ≤ r) (ha : -r ≤ a ∧ a ≤ r)
    (e : a = n+x+(2*r/3)*z)
    (hz : -(3/2)*m ≤ z ∧ z ≤ (3/2)*m) :
    a^2 ≤ 2*n^2 + 2*x^2 + 2*r^2*m := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr ha.2)
  have h₂ := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr ha.1)
  have h := mul_le_mul_of_nonneg_left
    (show 2*a*z ≤ 3*r*m by linarith only [h₁,h₂]) hr
  rw [e] at h ⊢
  linarith only [h,sq_nonneg (n-x),sq_nonneg (r*z)]

theorem drift_point (hr : 0 ≤ r) (u v : V) :
    r*(C.K u v*B.drift u v ^ 2) ≤
      (8*r^2/9)*(B.S u v*B.noise u v ^ 2) +
      4*(B.S u v*B.loss u ^ 2 + B.S u v*B.loss v ^ 2) +
      (2*r^2)*(B.S u v*B.L u v) + r^2*B.D u v := by
  have h (w : V) : B.D u w = r*C.K u w - B.S u w := rfl
  rcases B.binary u v with hv|hv
  · have hz : C.K u v = 0 := B.support u v hv
    simp only [h,hv,hz,mul_zero,zero_mul,sub_zero,add_zero,le_refl]
  have main := bounded_sum hr (B.drift_range u v) (B.on_tips hv) (B.rest_bounds hv)
  have range := abs_le.mpr (B.drift_range u v)
  have f := pow_le_pow_left₀ (abs_nonneg _) range 2
  rw [sq_abs] at f
  have t := mul_le_mul_of_nonneg_left f (B.D_lo u v)
  have g : r*C.K u v = 1+B.D u v := by rw [h,hv]; ring
  rw [hv,← mul_assoc,g]
  linarith only [main,B.excess_square u v,t]

theorem drift_second (hr : 0 < r) :
    B.driftSq ≤ r*(4*gap r - 2*B.q + 3*B.δ) := by
  have h := C.a.jmono (B.drift_point hr.le)
  rw [Law.jleft,Law.jadd,Law.jadd,Law.jadd,Law.jleft,Law.jleft,Law.jadd,
    Law.jleft,Law.jleft] at h
  have noise := mul_le_mul_of_nonneg_left B.noise_gap (sq_nonneg r)
  unfold driftSq
  rw [C.star_tips]
  apply le_of_mul_le_mul_left _ hr
  have a := B.loss_sq_left
  have b := B.loss_sq_right
  unfold q at noise ⊢
  unfold δ at a b ⊢
  linarith only [noise,a,b,h]

end Screen

#print axioms Screen.bounded_sum
#print axioms Screen.drift_point
#print axioms Screen.drift_second
end Bounds934
