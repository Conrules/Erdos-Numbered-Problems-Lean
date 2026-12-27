import ErdosGraph3.LineRows

/-!
# A lower bound separated from the two-step mean

Minorize Z² by FZ/2 - F²/16, then insert the exact support
identity in the cross term. Retaining the two-step mean A2
in this inequality avoids losing the same error twice.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} (B : Screen C)

theorem independent_lead (x y : V) :
    (1/2)*(3*p*(C.K x y * B.Z x y) - (3*(1001/500))*B.D x y - B.Z x y)
      - (1/16)*B.F x y ^2 ≤ B.Z x y ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (B.Z_bounds x y).2 (B.D_lo x y)
  have e := sq_nonneg (B.Z x y - B.F x y/4)
  unfold D at h
  unfold F at e
  unfold D F
  unfold p at h e ⊢
  simp only [show C.square.K = C.K from rfl] at h ⊢
  linarith only [h,e]

theorem independent_lower :
    (1/2)*(3*p*B.A2 - (3*(1001/500))*B.δ - B.ms) -
      (1/16)*(2+B.z) ≤ B.independent := by
  have h := C.a.jmono B.independent_lead
  rw [Law.jsub,Law.jleft,Law.jsub,Law.jsub,Law.jleft,Law.jleft,Law.jleft,
    B.Z_mean] at h
  rw [← B.zero]
  exact h

theorem lower_numerical {z q δ a m b i u v : ℝ}
    (he : z = 1/500-3*δ) (hq : 0 ≤ q) (hg : q + (1/2)*δ ≤ 1/1000)
    (ha : a ≤ 1/2+(7/4)*z-9*q+9/1000)
    (hm : m ≤ 9*p*δ+(1/500)^2)
    (hb : b = 4+4*z+m)
    (hi : (1/2)*(3*p*a - (3*(1001/500))*δ - m) - (1/16)*(2+z) ≤ i)
    (hu : 1+4*z-18*q ≤ u)
    (hv : (1/2)*u - (1/16)*b + (9/16)*i ≤ v) :
    a - 1/4 + 113/2000 < v := by
  unfold p at hm hi
  linarith only [he,hq,hg,ha,hm,hb,hi,hu,hv]

theorem lower : B.A2 - 1/4 + 113/2000 < B.M C.K :=
  lower_numerical B.z_eq B.q_lo B.deficit B.A2_bound B.ms_le
    B.diag_eq B.independent_lower B.edge_lower B.moment_lower

end Screen

#print axioms Screen.independent_lower
#print axioms Screen.lower
end Bounds934
