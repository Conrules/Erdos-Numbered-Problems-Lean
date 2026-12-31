import ErdosGraph3.BalancedCubicTangent

/-!
# A uniform estimate with a quadratic allowance

Rows of size below x²/2 can pay for the entire error in
the coarse bound. Above this cutoff the tangent applies,
and above x²+2 its correction is at most −2x²/3.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

def centre (x : ℝ) := x^2+x

lemma small (p : 12 ≤ x) (q : 2*y ≤ x^2) :
    x^3+2/3*x^2 ≤ (y-centre x)^2 := by
  have t : 0 ≤ x := by linarith
  have i : x^2/2+x ≤ centre x - y := by unfold centre; linarith
  rw [show (y-centre x)^2 = (centre x-y)^2 by ring]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) i 2)
  linarith only [sq_nonneg x,sq_nonneg (x^2)]

lemma large (p : 12 ≤ x) (q : x^2 ≤ 2*y)
    (h : (3*y^2 - x^2) * (z - x^2*y) ≤ x^2*y*(x^2-3*y+2)) :
    z ≤ x^2*y - 2/3*x^2 + (y-centre x)^2 := by
  have t : 0 < x := by linarith
  have u : x ≤ y := by nlinarith
  have f : 0 < 3*y^2-x^2 := by nlinarith
  by_cases w : x^2+2 ≤ y
  · have g : z-x^2*y ≤ -(2/3)*x^2 := by
      apply le_of_mul_le_mul_left _ f
      refine h.trans ?_
      have b := mul_nonneg (show 0 ≤ x^2*y by have : 0 < y := t.trans_le u; positivity)
        (sub_nonneg.mpr w)
      linarith only [b,sq_nonneg (x^2)]
    linarith only [g,sq_nonneg (y-centre x)]
  · have b : z-x^2*y ≤ 0 := by
      apply le_of_mul_le_mul_left _ f
      rw [mul_zero]
      refine h.trans (mul_nonpos_of_nonneg_of_nonpos ?_ ?_)
      · have : 0 < y := by linarith
        positivity
      · nlinarith
    have g := pow_le_pow_left₀ (show 0 ≤ x-2 by linarith)
      (show x-2 ≤ centre x-y by unfold centre; linarith) 2
    linarith only [b,g,mul_nonneg t.le (sub_nonneg.mpr p)]

#print axioms small
#print axioms large
end Bounds714.Cubic
