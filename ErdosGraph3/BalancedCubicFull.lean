import ErdosGraph3.BalancedCubicError

/-!
# Second and third corrections at the larger order

The identity for x³=q³−q²+q−1 gives a positive remainder
after the term −1/3 in the degree. Bounding it retains the
coefficient 28/81 at the next order.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

lemma full_shift (p : 2 ≤ y) (z : 0 ≤ x) (q : y^3 - x^3 = y^2-y+1) :
    x ≤ y ∧ y ≤ x+1/2 := by
  have t : 0 < y := by linarith
  constructor
  · exact le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) t.le (by nlinarith)
  · suffices y-1/2 ≤ x by linarith
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) z
    nlinarith only [q,p,mul_nonneg t.le (sub_nonneg.mpr p)]

lemma shift_lower (p : 2 ≤ y) (z : 0 ≤ x) (q : y^3 - x^3 = y^2-y+1) :
    x-1 ≤ 3*x*(y-x) := by
  obtain ⟨i,j⟩ := full_shift p z q
  have t : 0 < y := by linarith
  have a : y^2-y+1 ≤ 3*y^2*(y-x) := by
    have b := mul_le_mul_of_nonneg_right (show y^2+y*x+x^2 ≤ 3*y^2 by nlinarith) (sub_nonneg.mpr i)
    linarith only [q,b]
  apply le_of_mul_le_mul_left _ (show 0 < y^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left a z,mul_le_mul_of_nonneg_left i t.le,z]

lemma full_identity (q : y^3 - x^3 = y^2-y+1) :
    (3*(y^2-x^2)-2*x+1) * den y x = ((y-x)^2+3)*(x+1) := by
  unfold den
  linear_combination 3*(y+x+1)*q

theorem full_term (p : 2 ≤ y) (z : 0 ≤ x) (q : y^3 - x^3 = y^2-y+1) :
    28/81 ≤ x*(y^2-x^2-2/3*x+1/3) := by
  obtain ⟨i,j⟩ := full_shift p z q
  have t : 0 < y := by linarith
  have g : 0 < den y x := by unfold den; positivity
  have d : den y x ≤ 3*x^2+3/2*x+1/4 := by
    unfold den
    nlinarith [pow_le_pow_left₀ t.le j 2]
  have b : 28*x-2 ≤ 9*x*((y-x)^2+3) := by
    linarith only [shift_lower p z q,mul_nonneg z (sq_nonneg (y-x-1/3))]
  apply le_of_mul_le_mul_right _ g
  linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ x+1),
    congrArg (fun a => x*a) (full_identity q),d,p,j]

#print axioms full_shift
#print axioms shift_lower
#print axioms full_identity
#print axioms full_term
end Bounds714.Cubic
