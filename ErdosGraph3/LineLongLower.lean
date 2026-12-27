import ErdosGraph3.LineMaskMean

/-!
# A lower bound for the long-time variance

The coefficient of the mean square of the biases does not
depend on time. In particular, the tangent loss for the
constant function does not accumulate with the exponent.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def testPower (j : ℕ) := C.star fun x u v => C.energy (C.go j (C.mix (B.pair x u v)))
def testVar (j : ℕ) := B.testPower j - (9/4)*B.spread

theorem individual (j : ℕ) (x u v : V) :
    1-B.size x + (4*j+2)*B.patternGain x u v - 4*B.bias x u v ^ 2 -
      ((9/4)*(4*j+2)^2)*B.maskErr x ≤
    4^j * (2*(C.energy (C.go j (C.mix (B.pair x u v))) -
      (9/4)*B.bias x u v ^ 2) + (9/2)*B.maskErr x) := by
  have h := C.adjusted_lower (B.pair x u v) (B.alive x) (B.alive_sq x)
    (B.pair_support x u v) (B.alive_hi x) (B.pair_energy_le x u v) j
  rw [B.pair_energy] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (C.adjusted_upper _ _ (B.pair_energy_le x u v) j) (by positivity))

theorem mean_inequality (j : ℕ) :
    1-B.s + (4*j+2)*C.star B.patternGain - 4*B.spread -
      ((9/4)*(4*j+2)^2)*C.a.E B.maskErr ≤
    4^j * (2*B.testVar j + (9/2)*C.a.E B.maskErr) := by
  have h := C.star_mono (B.individual j)
  rw [C.star_sub,C.star_sub,C.star_add,C.star_root,Law.sub,Law.const,
    B.mean_size,C.star_left,C.star_left,C.star_left,C.star_root,C.star_left,
    C.star_add,C.star_left,C.star_sub,C.star_left,C.star_left,C.star_root] at h
  exact h

theorem long_lower (j : ℕ) :
    1-r - 4*B.spread - (5*(4*j+2)+(9/4)*(4*j+2)^2)*gap r ≤
      4^j * (2*B.testVar j + (9/2)*gap r) := by
  have a := mul_le_mul_of_nonneg_left B.pattern_gain (show (0:ℝ) ≤ 4*j+2 by positivity)
  have b := mul_le_mul_of_nonneg_left B.mask_mean (sq_nonneg (4*(j:ℝ)+2))
  have c := mul_le_mul_of_nonneg_left B.mask_mean (show (0:ℝ) ≤ 4^j by positivity)
  linarith only [B.mean_inequality j,a,b,c,B.δ_eq,B.δ_lo]

end Screen

#print axioms Screen.mean_inequality
#print axioms Screen.long_lower
end Bounds934
