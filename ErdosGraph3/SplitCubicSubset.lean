import ErdosGraph3.SplitCubicChoices

/-!
# Moment gains for a family of marked subsets

For a common column Gram matrix the gain is the three-halves
power of the family size. If only the cubic moments agree the
gain is the family size.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {μ : X → ℝ} {ν : Y → ℝ} {τ : Z → ℝ} {W : X → Y → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {U : X → Y → ℝ} {V : I → X → Y → ℝ}
  {D : Finset (Finset I)} {J : Finset I} {K : ℝ}

def cost (μ : X → ℝ) (ν : Y → ℝ) (U : X → Y → ℝ) (V : I → X → Y → ℝ) :=
  ∑ s, uniform s * cubic μ ν (onOff U V s)

def col (μ : X → ℝ) (ν : Y → ℝ) (W : X → Y → ℝ) :=
  (op μ ν W)ᵀ * op μ ν W

theorem subset_bound (μ : X → ℝ) (ν : Y → ℝ) (U : X → Y → ℝ)
    (V : I → X → Y → ℝ) (D : Finset (Finset I)) :
    ∑ d ∈ D, cubic μ ν (marked U V d) ≤ cost μ ν U V := by
  have h := coefficients uniform_nn (uniform_sum I) (orthogonal I) (fun s => op μ ν (onOff U V s))
  simp only [identify] at h
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (fun d _ _ => T_pos (op μ ν (marked U V d)))) h

theorem same (e : ∀ d ∈ D, cubic μ ν (marked U V J) ≤ cubic μ ν (marked U V d)) :
    D.card * cubic μ ν (marked U V J) ≤ cost μ ν U V := by
  apply le_trans _ (subset_bound μ ν U V D)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum e

theorem common_gram (e : ∀ d ∈ D, col μ ν (marked U V d) = col μ ν (marked U V J)) :
    (√(D.card : ℝ))^3 * cubic μ ν (marked U V J) ≤ cost μ ν U V := by
  apply repeated uniform_nn (uniform_sum I) (orthogonal I)
    (fun s => op μ ν (onOff U V s)) D (op μ ν (marked U V J))
  intro d h
  rw [identify]
  exact e d h

#print axioms subset_bound
#print axioms same
#print axioms common_gram
end Bounds562.Cubic
