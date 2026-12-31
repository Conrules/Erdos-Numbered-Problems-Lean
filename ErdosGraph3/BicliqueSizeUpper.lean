import ErdosGraph3.BicliqueSizeDimensions

/-!
# Upper bound for the diagonal size Ramsey number

For Erdős 560 the first correction to the leading upper bound
(e/2) n³ 2ⁿ here is negative, of relative order 1/√n.
The assertion concerns an upper bound, not an asymptotic equality.
-/

noncomputable section
namespace Bounds560
open Finset SimpleGraph Real Bounds560.Matrix Bounds567.Packing
open scoped Classical

variable {V W Z : Type} {G F : SimpleGraph V} {X : Finset W} {Y : Finset Z}
  {m n k a b : ℕ} {r t : ℝ} {A : W → Z → Prop}

theorem upper_with_rounding (h : 4096 ≤ n) :
    (size n:ℝ) ≤ (n:ℝ)^2/2 * (reach n+1) := by
  have e := Nat.cast_le (α := ℝ) |>.mpr (exact_upper h)
  unfold columns at e
  push_cast at e
  exact e.trans (mul_le_mul (by linarith only [(half_bounds n).1])
    (add_le_add_left (Nat.floor_le (reach_pos h).le) _) (by positivity) (by positivity))

theorem upper (h : 4096 ≤ n) :
    (size n:ℝ) ≤ exp 1/2 * (n:ℝ)^2 * 2^n *
      ((n:ℝ) - √(n:ℝ)/2 + 8*√(√(n:ℝ)) + 6) := by
  have j : 1 ≤ (2:ℝ)^n * exp 1 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_exp (by norm_num))
  have w := upper_with_rounding h
  unfold reach intercept at w
  rw [(roots h).2,sq_sqrt (by positivity)] at w
  linarith only [w,mul_le_mul_of_nonneg_left j (sq_nonneg (n:ℝ))]
#print axioms upper_with_rounding
#print axioms upper
end Bounds560
