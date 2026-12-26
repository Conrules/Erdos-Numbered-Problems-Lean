import ErdosGraph3.RadoPositions

/-!
# The cubic certificate after coupling

With k+1 the current independence bound, the individual charge has
a positive term 0.05 b^2 at shortfall b. The negative second moment
from counting deleted vertices absorbs that term and leaves 0.95.
-/

noncomputable section
namespace Bounds112.Quarter

def fixed (k : ℝ) : ℝ := W k * (P k + 2*(k+1)+1) +
    8*(k+1)+2 + 0.083*(k+1)^2 + 10
def rate (k : ℝ) : ℝ := 4*(k+1)+1 - W k - 0.58*(k+1) + 5.5

theorem cubic {k a : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) :
    (W (k+1)+a) * (fixed k + rate k * a - 0.95*a^2) ≤
    (W k+2+a) * (W (k+1)*P (k+1)) := by
  have b : 0 ≤ (0.95*a+2.2663*k)*(a-0.427*k)^2 := by positivity
  have c : 0 ≤ 11*(a-0.41*k)^2 := by positivity
  have d : 0 ≤ a*k^2 := by positivity
  have e : 0 ≤ k^3 := by positivity
  unfold fixed rate W P
  linarith only [hk,ha,b,c,d,e,mul_nonneg ha hk,sq_nonneg k,sq_nonneg a]

theorem step {k a u : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (h : (W k+2+a)*u + 0.95*a^2 ≤ fixed k + rate k * a) :
    a*u + W (k+1)*u ≤ W (k+1)*P (k+1) := by
  have n : 0 ≤ W (k+1)+a := by unfold W; positivity
  have m : 0 < W k+2+a := by unfold W; positivity
  apply le_of_mul_le_mul_left _ m
  linarith only [mul_le_mul_of_nonneg_left h n,cubic hk ha]

#print axioms step
end Bounds112.Quarter
