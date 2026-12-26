import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A cubic certificate for the mean shortfall estimate

The main homogeneous part has a double-root approximation at 0.40027.
All decimal constants in this file denote exact rational numbers.
-/

noncomputable section
namespace Bounds112.Mean

def P (k : ℝ) := (7687*k^2 + 27200*k + 6300)/10000
def W (k : ℝ) := 3*k + 4.4

theorem poly {k a : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) :
    (W (k+1)+a) * (W k*P k + W k*(2*(k+1)+1) + 8*(k+1)+2 +
      (4*(k+1)+1-W k)*a - a^2) ≤
    (W k+2+a) * (W (k+1)*P (k+1)) := by
  have b : 0 ≤ (a+2.80054*k)*(a-0.40027*k)^2 := by positivity
  have c : 0 ≤ 6.8*(a-0.368*k)^2 := by positivity
  have d : 0 ≤ a*k^2 := by positivity
  have e : 0 ≤ k^3 := by positivity
  unfold W P
  linarith only [hk,ha,b,c,d,e,mul_nonneg ha hk,sq_nonneg k]

theorem step {k a u : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (h : (W k+2+a)*u + a^2 ≤ W k*P k + W k*(2*(k+1)+1) + 8*(k+1)+2 +
      (4*(k+1)+1-W k)*a) :
    a*u + W (k+1)*u ≤ W (k+1)*P (k+1) := by
  have n : 0 ≤ W (k+1)+a := by unfold W; positivity
  have m : 0 < W k+2+a := by unfold W; positivity
  apply le_of_mul_le_mul_left _ m
  linarith only [mul_le_mul_of_nonneg_left h n,poly hk ha]

#print axioms step
end Bounds112.Mean
