import ErdosGraph3.BalancedCubicBase

/-!
# A tangent estimate for entries above one per row

Take the tangent to the cube at x²m for m columns and at
most x³ rows. Its slope offsets the linear term in the moment,
leaving a signed correction that depends on m.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

lemma cubic_tangent (q : 0 ≤ y) (r : 0 ≤ z)
    (h : z^3 ≤ (x^3)^2 * (y^3-3*y^2+2*y+z)) (t : 0 < x) :
    (3*y^2 - x^2) * (z - x^2*y) ≤ x^2*y*(x^2-3*y+2) := by
  have b := mul_nonneg (sq_nonneg (z-x^2*y)) (show 0 ≤ z+2*x^2*y by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < x^4 by positivity)
  linarith only [b,h]

theorem tangent (h : Free P R C 2 3) (t : 0 < x) (s : (#R:ℝ) ≤ x^3) :
    ∃ z : ℝ, (entries P R C:ℝ) ≤ z + #R ∧
      (3*(#C:ℝ)^2-x^2)*(z-x^2*#C) ≤ x^2*#C*(x^2-3*#C+2) := by
  obtain ⟨S,e,l⟩ := excess h
  have b : (S:ℝ)^3 ≤ (#R:ℝ)^2 * (↑((#C).descFactorial 3) + (S:ℝ)) := by
    exact_mod_cast l
  have c := b.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) s _) (by positivity))
  rw [desc] at c
  exact ⟨S,by exact_mod_cast e,cubic_tangent (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) c t⟩

#print axioms cubic_tangent
#print axioms tangent
end Bounds714.Cubic
