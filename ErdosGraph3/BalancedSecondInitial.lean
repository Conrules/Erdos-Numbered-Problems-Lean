import ErdosGraph3.BalancedSecondWidths

/-!
# All widths at the base of the induction

When the width ratio A is at most one half, the quadratic
term 2r(A−1)² absorbs the error from the narrow case. When
A is larger, use the signed factorial estimate directly.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

theorem base (f : Free P R C 2 r) (h : 1 ≤ r) (u : 0 < x)
    (d : (#R:ℝ) ≤ x^r) (i : 4*(r:ℝ)^2 ≤ x) :
    Estimate x r 2 #C (entries P R C) := by
  let A := width x 2 #C
  have v : 0 ≤ A := by unfold A width; positivity
  have p : potential 2 A = (A-1)^2 := by rw [potential,Nat.cast_ofNat]; ring
  have g : 0 ≤ factor r := by unfold factor; positivity
  have k : cost r 2 = 4*(r:ℝ)^3 := by rw [cost]
  have l := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_one v r) (cost_pos r 2)) u.le
  rw [k, mul_one] at l
  rw [Estimate,reference u,k]
  change _ ≤ half r + factor r*potential 2 A + 4*(r:ℝ)^3*weight r A/x
  rw [p]
  rcases le_total (x/2) ((#C:ℝ)/x) with e|e
  · exact (broad f h u d i e).trans
      (add_le_add (le_add_of_nonneg_right (mul_nonneg g (sq_nonneg _))) l)
  have z : A ≤ 1/2 := by
    rw [div_le_iff₀ u] at e
    unfold A width
    rw [div_le_iff₀ (by positivity)]
    linarith
  have m : 1/4 ≤ (A-1)^2 := by nlinarith [sq_nonneg (A-1/2)]
  have y := mul_le_mul_of_nonneg_left m g
  have b := narrow f h u d
  unfold half factor at *
  linarith only [y,b,l,show 0 ≤ 4*(r:ℝ)^3/x by positivity]

#print axioms base
end Bounds714.Second
