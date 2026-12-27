import ErdosGraph3.LineShares
import ErdosGraph3.LineDecompose

/-!
# The two-step support contradiction

Under the stationary two-step law, the mean squared distance
of Z from one half is simultaneously at most and strictly
greater than 113/2000. The constant p is 167/500.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} (B : Screen C)

def variance := C.a.J fun x y => C.K x y * (B.Z x y-1/2)^2

theorem on_each (x y : V) :
    p * (C.K x y * (B.Z x y-1/2)^2) ≤
      ((200/112)*(3*p)^2)*(B.S x y * B.noise x y ^ 2) +
      (200/87)*(36*(B.S x y * B.loss x ^2) + 12*(B.S x y * B.loss y ^2)) +
      (1/5000)*B.S x y + (9*p*(188/125))*(B.S x y*B.L x y) +
      (188/125)^2 * B.D x y := by
  rcases B.binary x y with h|h
  · have hK : C.K x y = 0 := B.support x y h
    simp only [D,h,hK,B.support x y h,mul_zero,zero_mul,sub_zero,add_zero,le_refl]
  have main := error_point (B.Z_bounds x y) (B.on_support h)
    (B.correction_sq x y) (B.rest_bounds h)
  have ht : |B.Z x y-1/2| ≤ 188/125 := by
    exact abs_le.mpr ⟨by linarith only [(B.Z_bounds x y).1],
      by linarith only [(B.Z_bounds x y).2]⟩
  have tail := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at tail
  have de := mul_le_mul_of_nonneg_right tail (B.D_lo x y)
  have eq : p*C.K x y = 1+B.D x y := by rw [D,h,show C.square.K = C.K from rfl]; ring
  rw [h,← mul_assoc p (C.K x y),eq]
  rw [add_mul (1:ℝ) (B.D x y)]
  simp only [one_mul,mul_one]
  rw [mul_comm (B.D x y)]
  exact add_le_add main de

theorem variance_hi : B.variance ≤ 113/2000 := by
  have h := C.a.jmono B.on_each
  rw [Law.jleft,Law.jadd,Law.jadd,Law.jadd,Law.jadd,
    Law.jleft,Law.jleft,Law.jadd,Law.jleft,Law.jleft,
    Law.jleft,Law.jleft,Law.jleft] at h
  exact upper_numerical B.δ_eq B.q_lo B.deficit B.noise_bound
    B.loss_sq_left B.loss_sq_right h

theorem variance_eq : B.variance = B.M C.K - B.A2 + 1/4 := by
  have eq (x y : V) : C.K x y * (B.Z x y-1/2)^2 =
      C.K x y * B.Z x y ^ 2 - C.K x y * B.Z x y + (1/4)*C.K x y := by ring
  have h := C.a.jcongr eq
  have tot : C.a.J C.K = 1 := by simp only [Law.J,C.row_K,Law.const]
  rw [Law.jadd,Law.jsub,Law.jleft,tot,mul_one] at h
  exact h

include B in
theorem impossible : False := by
  linarith only [B.lower,B.variance_eq,B.variance_hi]

end Screen

#print axioms Screen.variance_hi
#print axioms Screen.variance_eq
#print axioms Screen.impossible
end Bounds934
