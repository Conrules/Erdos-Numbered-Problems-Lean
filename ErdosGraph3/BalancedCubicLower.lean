import ErdosGraph3.BalancedCubicFull
import ErdosGraph3.BalancedCubicOrders

/-!
# Lower bounds retaining the term of order two thirds

At the two endpoint orders, the quadratic norm construction
has the same first two coefficients but different linear terms.
All prime powers are allowed.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k q : ℕ} {x y z a b c d : ℝ}

open Bounds1158 Bounds714.Norm

def lower_value (n : ℕ) (b c : ℝ) := (n:ℝ)^((5:ℝ)/3) +
  2/3*(n:ℝ)^((4:ℝ)/3) - b*(n:ℝ) + c*(n:ℝ)^((2:ℝ)/3)

lemma lower_eq (n : ℕ) (b c : ℝ) (e : x = scale n 3 1) :
    lower_value n b c = x^5+2/3*x^4-b*x^3+c*x^2 := by
  rw [e,root n (by decide : 0 < 3),power,power,power,lower_value]
  norm_num

theorem lower_affine (h : IsPrimePow q) :
    lower_value (order q) (2/3) (10/81) ≤ 2*(exPair (order q) 3:ℝ) := by
  let x := scale (order q) 3 1
  have b : 0 ≤ x := by unfold x scale; positivity
  have a := lower_term (number h) b (affine_size h)
  refine le_trans ?_ (affine_count h)
  rw [lower_eq _ _ _ (rfl : x = _),← root (order q) (by decide : 0 < 3)]
  change x^5+2/3*x^4-2/3*x^3+10/81*x^2 ≤ x^3*((q:ℝ)^2-1)
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg x)]

theorem lower_projective (h : IsPrimePow q) :
    lower_value (full_order q) (1/3) (28/81) ≤ 2*(exPair (full_order q) 3:ℝ) := by
  let x := scale (full_order q) 3 1
  have b : 0 ≤ x := by unfold x scale; positivity
  have a := full_term (number h) b (full_size h)
  refine le_trans ?_ (full_count h)
  rw [lower_eq _ _ _ (rfl : x = _),← root (full_order q) (by decide : 0 < 3)]
  change x^5+2/3*x^4-1/3*x^3+28/81*x^2 ≤ x^3*(q:ℝ)^2
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg x)]

#print axioms lower_eq
#print axioms lower_affine
#print axioms lower_projective
end Bounds714.Cubic
