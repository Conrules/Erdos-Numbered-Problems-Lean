import ErdosGraph3.LineMismatch
import ErdosGraph3.LineDeficit

/-!
# Averaging the adjustment for the central row

Use the pointwise upper bound on the bias to estimate its cross
term with the nonnegative adjustment. The mean bias is nonnegative
because the two neighbours are independent given the centre.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def meanDrift := C.star (fun _ u v => B.drift u v)
def driftSq := C.star (fun _ u v => B.drift u v ^ 2)

theorem mean_drift : -B.q ≤ B.meanDrift := by
  have h := B.bias_nonneg
  rw [C.star_eq B.bias_eq] at h
  have eq (x : V) : B.loss x/2 = (1/2) * B.loss x := by ring
  simp_rw [eq] at h
  rw [C.star_left,C.star_add,C.star_add,C.star_sub,C.star_const,
    C.star_left,C.star_root,B.mean_loss] at h
  unfold meanDrift
  linarith only [h,B.leak_mean,B.budget]

theorem adjust_point (x u v : V) :
    B.bias x u v ^ 2 ≤
      4*(B.drift u v ^ 2 - (2*gap r)*B.drift u v + gap r ^ 2 +
        ((1-r)/2+r/4)*B.loss x + (1-r)*B.leak x u v) := by
  have nn := B.loss_lo x
  have lo := (B.leak_range x u v).1
  have h := mul_le_mul_of_nonneg_right (B.bias_hi x u v)
    (show 0 ≤ B.loss x/2+B.leak x u v by positivity)
  rw [B.bias_eq,show B.size x = r-B.loss x from by linarith only [B.loss_eq x]] at h
  rw [B.bias_eq]
  linarith only [h,sq_nonneg (B.leak x u v),mul_le_mul_of_nonneg_right (B.loss_hi x) nn]

theorem spread_ceiling (hr : r ≤ 1) (hg : 0 ≤ gap r) :
    B.spread ≤
      4*(B.driftSq + (2*gap r)*B.q + gap r ^ 2 +
        ((1-r)/2+r/4)*B.δ + (1-r)*(2*B.q)) := by
  have h := C.star_mono B.adjust_point
  rw [C.star_left,C.star_add,C.star_add,C.star_add,C.star_sub,C.star_left,
    C.star_const,C.star_left,C.star_root,B.mean_loss,C.star_left] at h
  have e := mul_le_mul_of_nonneg_left B.mean_drift (show 0 ≤ 2*gap r by positivity)
  have f := mul_le_mul_of_nonneg_left B.leak_mean (sub_nonneg.mpr hr)
  unfold meanDrift at e
  unfold spread driftSq
  linarith only [e,f,h]

end Screen

#print axioms Screen.mean_drift
#print axioms Screen.adjust_point
#print axioms Screen.spread_ceiling
end Bounds934
