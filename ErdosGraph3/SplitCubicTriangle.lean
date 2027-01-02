import ErdosGraph3.SplitCubicForm

/-!
# Cubic Hölder inequality around a triangle

This gives (2.6) of the proposed argument in a form without
fractional exponents. The three finite index spaces are arbitrary.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

theorem mixed (A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Y Z ℝ) :
    |trace (Uᵀ * A * V)|^3 ≤ T A * T U * T V := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (square A U V) 3
  have t := mul_le_mul (form_cube A U) (form_cube Aᵀ V)
    (pow_nonneg (form_pos Aᵀ V) 3) (mul_nonneg (T_pos A) (sq_nonneg _))
  rw [← mul_pow,T_transpose] at t
  refine (sq_le_sq₀ (pow_nonneg (abs_nonneg _) 3)
    (mul_nonneg (mul_nonneg (T_pos _) (T_pos _)) (T_pos _))).mp ?_
  rw [← pow_mul,Nat.mul_comm, pow_mul,sq_abs]
  exact (h.trans t).trans_eq (by ring)

theorem triangle (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) (C : Matrix Z X ℝ) :
    |trace (A * B * C)|^3 ≤ T A * T B * T C := by
  have h := mixed B Aᵀ C
  rw [transpose_transpose,T_transpose,mul_comm (T B) (T A)] at h
  exact h

#print axioms mixed
#print axioms triangle
end Bounds562.Cubic
