import ErdosGraph3.SplitCubicTensor

/-!
# A weighted Cauchy inequality for the cubic trace

Weights a and b are square roots of the row and column masses.
Zero weights are permitted. An entry of the matrix must vanish
when its product base mass is zero.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {a : X → ℝ} {b : Y → ℝ} {A : Matrix X Y ℝ}

def mass (a : X → ℝ) (b : Y → ℝ) (A : Matrix X Y ℝ) :=
  ∑ i, ∑ j, a i * b j * A i j

def charge (a : X → ℝ) (b : Y → ℝ) (A : Matrix X Y ℝ) :=
  ∑ i, ∑ j, A i j * ((a i)⁻¹ * (b j)⁻¹ * (root A * A) i j ^ 2)

theorem mass_pos (u : ∀ i, 0 ≤ a i) (v : ∀ j, 0 ≤ b j) (p : ∀ i j, 0 ≤ A i j) :
    0 ≤ mass a b A :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (u i) (v j)) (p i j)

theorem cancel (x y z w : ℝ) (h : x*y = 0 → z = 0) :
    (z*w)^2 ≤ x*y*z * (z*(x⁻¹*y⁻¹*w^2)) := by
  by_cases k : x*y = 0
  · simp [h k]
  apply le_of_eq
  have hx := left_ne_zero_of_mul k
  have hy := right_ne_zero_of_mul k
  field_simp

theorem energy (u : ∀ i, 0 ≤ a i) (v : ∀ j, 0 ≤ b j) (p : ∀ i j, 0 ≤ A i j)
    (h : ∀ i j, a i * b j = 0 → A i j = 0) :
    T A^2 ≤ mass a b A * charge a b A := by
  have f := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (X × Y))
    (f := fun w => a w.1 * b w.2 * A w.1 w.2)
    (g := fun w => A w.1 w.2 * ((a w.1)⁻¹ * (b w.2)⁻¹ * (root A * A) w.1 w.2 ^ 2))
    (r := fun w => A w.1 w.2 * (root A * A) w.1 w.2)
    (fun w _ => mul_nonneg (mul_nonneg (u w.1) (v w.2)) (p _ _))
    (fun w _ => mul_nonneg (p _ _) (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (u _)) (inv_nonneg.mpr (v _))) (sq_nonneg _)))
    (fun w _ => cancel _ _ _ _ (h _ _))
  rw [T_sum]
  simpa only [Fintype.sum_prod_type,mass,charge] using f

theorem charge_cube (a : X → ℝ) (b : Y → ℝ) (A : Matrix X Y ℝ) :
    |charge a b A|^3 ≤ T A * T (dup a⁻¹ A) * T (dup b⁻¹ Aᵀ) := by
  have h := mixed_entry A (dup a⁻¹ (root A)) (dup b⁻¹ Aᵀ)
  simpa only [paired,transpose_transpose,dup_T,Pi.inv_apply,charge] using h

#print axioms energy
#print axioms charge_cube
end Bounds562.Cubic
