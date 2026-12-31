import ErdosGraph3.BalancedSecondFactorial

/-!
# An affine minorant for the factorial moment

Use the tangent inequality twice to eliminate the power
of degree r−1. At b ≥ x/2 and x ≥ 4r² the coefficient
that remains after cancellation is at least x/4.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

def gap (r : ℕ) (b : ℝ) := b - ((r:ℝ)-1)*half r

lemma margin (h : 1 ≤ r) (i : 4*(r:ℝ)^2 ≤ x) (j : x/2 ≤ b) :
    x/4 ≤ gap r b := by
  have s : (1:ℝ) ≤ r := by exact_mod_cast h
  unfold gap
  linarith only [i,j,mul_le_mul_of_nonneg_left (half_le r) (sub_nonneg.mpr s),s]

lemma local_tangent (h : 1 ≤ r) (p : 0 ≤ b) (g : 0 ≤ gap r b) (d : ℕ) :
    gap r b*(r*b^(r-1))*(d:ℝ) ≤ b*d.descFactorial r +
      (half r+gap r b*((r:ℝ)-1))*b^r := by
  have t : gap r b*(d:ℝ)^r ≤ b*d.descFactorial r + half r*b^r := by
    unfold gap
    linarith only [mul_le_mul_of_nonneg_left (desc_lower d h) p,
      mul_le_mul_of_nonneg_left (reverse (Nat.cast_nonneg d) p h) (half_nonneg h)]
  linarith only [t,mul_le_mul_of_nonneg_left (reverse p (Nat.cast_nonneg d) h) g]

lemma solve_gap (h : 1 ≤ r) (p : 0 < b)
    (s : gap r b*(r*b^(r-1))*a ≤ b*(B*b^r) +
      B*((half r+gap r b*((r:ℝ)-1))*b^r)) :
    gap r b*(a-B*b) ≤ B*half r*b := by
  have t : 0 < (r:ℝ) := by exact_mod_cast h
  have w : b^r = b^(r-1)*b := by rw [← pow_succ,Nat.sub_add_cancel h]
  rw [w] at s
  apply le_of_mul_le_mul_left _ (show 0 < r*b^(r-1) by positivity)
  unfold gap at *
  linarith only [s]

#print axioms margin
#print axioms local_tangent
#print axioms solve_gap
end Bounds714.Second
