import ErdosGraph3.SplitCubicMass

/-!
# The fifth-power inequality with one side doubled

Cubing the weighted Cauchy inequality and applying the triangle
trace bound gives the exponent five. The row and column factors
are precisely the two matrices with one side duplicated.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {a : X → ℝ} {b : Y → ℝ} {A : Matrix X Y ℝ}

theorem doubling (u : ∀ i, 0 ≤ a i) (v : ∀ j, 0 ≤ b j) (p : ∀ i j, 0 ≤ A i j)
    (h : ∀ i j, a i * b j = 0 → A i j = 0) :
    T A^5 ≤ mass a b A^3 * T (dup a⁻¹ A) * T (dup b⁻¹ Aᵀ) := by
  have m := mass_pos u v p
  rcases (T_pos A).eq_or_lt with z|z
  · rw [← z,zero_pow (by decide : (5:ℕ) ≠ 0)]
    exact mul_nonneg (mul_nonneg (pow_nonneg m 3) (T_pos _)) (T_pos _)
  have j := (energy u v p h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) m)
  have t := pow_le_pow_left₀ (sq_nonneg _) j 3
  rw [mul_pow] at t
  have g := t.trans (mul_le_mul_of_nonneg_left (charge_cube a b A) (pow_nonneg m 3))
  apply le_of_mul_le_mul_left _ z
  linarith only [g]

def operator (a : X → ℝ) (b : Y → ℝ) (W : X → Y → ℝ) : Matrix X Y ℝ :=
  Matrix.of fun i j => a i * b j * W i j

def double (W : X → Y → ℝ) (i : X) (j : Y × Y) := W i j.1 * W i j.2
def twice (b : Y → ℝ) (j : Y × Y) := b j.1 * b j.2

omit [Fintype X] [Fintype Y] in
theorem dup_eq (a : X → ℝ) (b : Y → ℝ) (W : X → Y → ℝ) :
    dup a⁻¹ (operator a b W) = operator a (twice b) (double W) := by
  ext i j
  simp only [operator,dup,twice,double,of_apply,Pi.inv_apply]
  by_cases h : a i = 0
  · simp [h]
  field_simp

omit [Fintype X] [Fintype Y] in
theorem trans (a : X → ℝ) (b : Y → ℝ) (W : X → Y → ℝ) :
    (operator a b W)ᵀ = operator b a (Function.swap W) := by
  ext i j
  simp only [operator,of_apply,transpose_apply,Function.swap,mul_comm]

#print axioms doubling
#print axioms dup_eq
#print axioms trans
end Bounds562.Cubic
