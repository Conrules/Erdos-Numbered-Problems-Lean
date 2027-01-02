import ErdosGraph3.BipartiteCubicMatrix

/-!
# Inverting the cubic density constraint

Use the tangent to n^(2/3)+n^(1/3) at (k+1)^3.
The constant term pays for the last term of the matrix bound.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds1158 Bounds1158.Matrix
variable {n k : ℕ} {x y a b c : ℝ}

lemma tangent (u : 0 ≤ x) (v : 0 ≤ a) :
    3*a^2*(x^2+x) ≤ 3*a^2*(a^2+a)+(2*a+1)*(x^3-a^3) := by
  linarith only [show 0 ≤ (x-a)^2*((2*a+1)*x+a^2+2*a) by positivity]

lemma contraction (p : 0 < x) (u : b ≤ x)
    (w : x^6 ≤ b*Bounds714.Cubic.ceiling x+x^3) :
    3*x^3 ≤ 3*b*(x^2+x)+10-2*b := by
  apply le_of_mul_le_mul_left _ (show 0 < x^3 by positivity)
  unfold Bounds714.Cubic.ceiling at w
  linarith only [w,mul_le_mul_of_nonneg_left u (sq_nonneg x)]

lemma invert (p : 0 < x) (z : 0 ≤ b) (u : b ≤ x)
    (w : x^6 ≤ b*Bounds714.Cubic.ceiling x+x^3) :
    x^3+2*b < b^3+3*b^2+13 := by
  have m := mul_le_mul_of_nonneg_left (contraction p u w) (sq_nonneg (b+1))
  have j := mul_le_mul_of_nonneg_left (tangent p.le
    (show 0 ≤ b+1 by positivity)) z
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ b^2+3*b+3 by positivity)
  linarith only [m,j,z]

#print axioms tangent
#print axioms contraction
#print axioms invert
end Bounds558.Cubic
