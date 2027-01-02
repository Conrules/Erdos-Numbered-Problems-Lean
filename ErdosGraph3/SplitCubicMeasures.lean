import ErdosGraph3.SplitCubicDoubling

/-!
# The doubling inequality for arbitrary finite base measures

This is the inequality (2.8) with the product bases displayed.
Each repeated variable is sampled independently. In particular
the base measures need not be normalized.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {μ : X → ℝ} {ν : Y → ℝ} {τ : Z → ℝ} {W : X → Y → ℝ}

def half (μ : X → ℝ) (x : X) := √(μ x)
def op (μ : X → ℝ) (ν : Y → ℝ) (W : X → Y → ℝ) := operator (half μ) (half ν) W
def cubic (μ : X → ℝ) (ν : Y → ℝ) (W : X → Y → ℝ) := T (op μ ν W)
def integral (μ : X → ℝ) (ν : Y → ℝ) (W : X → Y → ℝ) :=
  ∑ i, ∑ j, μ i * ν j * W i j

omit [Fintype X] in
theorem half_twice (h : ∀ i, 0 ≤ μ i) : twice (half μ) = half (twice μ) := by
  ext i
  exact (Real.sqrt_mul (h _) _).symm

theorem mass_op (u : ∀ i, 0 ≤ μ i) (v : ∀ j, 0 ≤ ν j) (W : X → Y → ℝ) :
    mass (half μ) (half ν) (op μ ν W) = integral μ ν W := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [op,operator,half,of_apply]
  rw [← mul_assoc,← sq,mul_pow,sq_sqrt (u i),sq_sqrt (v j)]

theorem two_copies (u : ∀ i, 0 ≤ μ i) (v : ∀ j, 0 ≤ ν j) (p : ∀ i j, 0 ≤ W i j) :
    cubic μ ν W ^ 5 ≤ integral μ ν W ^ 3 * cubic μ (twice ν) (double W) *
      cubic ν (twice μ) (double (Function.swap W)) := by
  have h := doubling (A := op μ ν W) (a := half μ) (b := half ν)
    (fun i => Real.sqrt_nonneg _) (fun j => Real.sqrt_nonneg _)
    (fun i j => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (p i j))
    (fun i j e => by simp only [op,operator,of_apply,e,zero_mul])
  rw [mass_op u v,op,dup_eq,trans,dup_eq,half_twice u,half_twice v] at h
  exact h

#print axioms mass_op
#print axioms two_copies
end Bounds562.Cubic
