import ErdosGraph3.SplitCubicMeasures

/-!
# The weighted triangle trace

The three kernels may be signed. Every vertex measure is
included exactly once in the triangle sum.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {μ : X → ℝ} {ν : Y → ℝ} {τ : Z → ℝ} {W : X → Y → ℝ}

def cycle (μ : X → ℝ) (ν : Y → ℝ) (τ : Z → ℝ)
    (U : X → Y → ℝ) (V : Y → Z → ℝ) (W : Z → X → ℝ) :=
  ∑ i, ∑ j, ∑ k, μ i * ν j * τ k * U i j * V j k * W k i

theorem cycle_eq (u : ∀ i, 0 ≤ μ i) (v : ∀ j, 0 ≤ ν j) (w : ∀ k, 0 ≤ τ k)
    (A : X → Y → ℝ) (B : Y → Z → ℝ) (C : Z → X → ℝ) :
    trace (op μ ν A * op ν τ B * op τ μ C) = cycle μ ν τ A B C := by
  rw [Matrix.mul_assoc]
  simp only [cycle,trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,op,operator,of_apply,half]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  calc
    _ = √(μ i)^2 * √(ν j)^2 * √(τ k)^2 * A i j * B j k * C k i := by ring
    _ = _ := by rw [sq_sqrt (u i),sq_sqrt (v j),sq_sqrt (w k)]

theorem measured_triangle (u : ∀ i, 0 ≤ μ i) (v : ∀ j, 0 ≤ ν j) (w : ∀ k, 0 ≤ τ k)
    (A : X → Y → ℝ) (B : Y → Z → ℝ) (C : Z → X → ℝ) :
    |cycle μ ν τ A B C| ^ 3 ≤ cubic μ ν A * cubic ν τ B * cubic τ μ C := by
  rw [← cycle_eq u v w]
  exact triangle _ _ _

#print axioms cycle_eq
#print axioms measured_triangle
end Bounds562.Cubic
