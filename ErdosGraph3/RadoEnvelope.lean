import ErdosGraph3.RadoPositions

/-!
# Converting the coupled cut to a quadratic cost

Use x = 2z + u - 2(k-r)(r+1). The old bounds imply x <= 2z.
The new coupling imposes a second constraint on x with coefficient
r+2. For large k/r the degree deficit on Z can simply be bounded
by 2rz. For smaller k/r we use the affine induction hypothesis on Z.
-/

noncomputable section
namespace Bounds112.Quarter

variable {k r x z : ℝ}

theorem large_ratio (hr : 0 ≤ r) (lo : 3.5*r ≤ k) (zs : z ≤ r*(r+2))
    (cap : x ≤ 2*z) (cut : (r+2)*x ≤ (4*r+4-k)*z + 2*(k-r)*(r+1)) :
    x ≤ E k r := by
  have floor := E_floor hr (k := k) (by linarith)
  have pos : 0 < r+2 := by linarith
  by_cases big : 4*r ≤ k
  · by_cases t : z ≤ 2*(r+1)
    · linarith only [cap,t,floor.2]
    have c := mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr (le_of_not_ge t))
    apply le_trans _ floor.1
    apply le_of_mul_le_mul_left _ pos
    linarith only [cut,c,zs,hr]
  · have t : (4*r+4-k)*z ≤ (4*r+4-k)*(r*(r+2)) :=
      mul_le_mul_of_nonneg_left zs (by linarith)
    apply le_trans _ (E_near hr lo)
    apply le_of_mul_le_mul_left _ pos
    have c := mul_nonneg (show 0 ≤ 4*r-k by linarith) (show 0 ≤ r+1 by linarith)
    linarith only [cut,t,c,hr]

theorem small_ratio (hr : 0 ≤ r) (lo : r ≤ k) (hi : k ≤ 3.5*r)
    (hz : 0 ≤ z) (zs : z ≤ P r) (cap : x ≤ 2*z)
    (cut : (r+2)*x ≤ (1.75*r-k-1)*z + W r*P r/2 + 2*(k-r)*(r+1)) :
    x ≤ E k r := by
  rcases le_total (1.75*r) k with b|b
  · have c := mul_nonneg (show 0 ≤ k-1.75*r+1 by linarith) (sub_nonneg.mpr cap)
    apply le_of_mul_le_mul_left _ (show 0 < k + 0.25*r + 5 by linarith)
    linarith only [cut,c,E_middle b hi]
  · have c := mul_le_mul_of_nonneg_left zs (show 0 ≤ 1.75*r-k by linarith)
    apply le_of_mul_le_mul_left _ (show 0 < r+2 by linarith)
    have d := E_high hr lo b
    unfold W at cut
    linarith only [cut,c,d,hz]

theorem envelope {u h : ℝ} (hr : 0 ≤ r) (lo : r ≤ k) (hz : 0 ≤ z)
    (zs : z ≤ r*(r+2)) (us : u ≤ (k-r)*(2*(r+1))) (hs : h ≤ 2*r*z)
    (coupled : 2*(k-r)*z + 2*(r+2)*u ≤ h + 4*(k-r)*(r+1)*(r+3))
    (zb : z ≤ P r) (ind : r < k → h + W r*z ≤ W r*P r) :
    2*z + u ≤ cost k r := by
  rw [cost_eq,add_comm (2*(k-r)*(r+1)),← sub_le_iff_le_add]
  have cap : 2*z + u - 2*(k-r)*(r+1) ≤ 2*z := by linarith only [us]
  rcases lo.eq_or_lt with e|e
  · subst k
    linarith only [cap,zb,E_full hr]
  rcases le_total (3.5*r) k with a|a
  · apply large_ratio hr a zs cap
    linarith only [coupled,hs]
  · apply small_ratio hr lo a hz zb cap
    have ih := ind e
    unfold W at ih ⊢
    linarith only [coupled,ih]

#print axioms envelope
end Bounds112.Quarter
