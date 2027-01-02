import ErdosGraph3.SplitCubicMoments

/-!
# Averaging column Gram matrices

The cubic trace is bounded below in expectation by evaluating
the Gram moment after averaging. This uses the supporting
inequality with a single test matrix.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {P Q : Matrix X X ℝ} {w : S → ℝ}

def average (w : S → ℝ) (A : S → Matrix Y X ℝ) :=
  ∑ s, w s • ((A s)ᵀ * A s)

theorem average_psd (u : ∀ s, 0 ≤ w s) (A : S → Matrix Y X ℝ) :
    (average w A).PosSemidef := psd_sum _ (fun s => (gram_col (A s)).smul (u s)) _

theorem lower (p : P.PosSemidef) (A : Matrix Y X ℝ) :
    3 * trace (CFC.sqrt P * (Aᵀ * A)) ≤ moment P + 2*T A := by
  simpa only [transpose_transpose,T_transpose,CFC.sqrt_mul_sqrt_self _ p.nonneg,moment]
    using support (CFC.sqrt_nonneg P).posSemidef Aᵀ

theorem linear (P : Matrix X X ℝ) (w : S → ℝ) (A : S → Matrix Y X ℝ) :
    trace (P * average w A) = ∑ s, w s * trace (P * ((A s)ᵀ * A s)) := by
  rw [average,Finset.mul_sum,trace_sum]
  simp only [Matrix.mul_smul,trace_smul,smul_eq_mul]

theorem jensen (u : ∀ s, 0 ≤ w s) (v : ∑ s, w s = 1) (A : S → Matrix Y X ℝ) :
    moment (average w A) ≤ ∑ s, w s * T (A s) := by
  let P := average w A
  have h : 3*moment P ≤ (∑ s, w s)*moment P + 2*∑ s, w s * T (A s) := by
    conv_lhs => rw [moment,linear]
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro s _
    linarith only [mul_le_mul_of_nonneg_left (lower (average_psd u A) (A s)) (u s)]
  rw [v] at h
  change moment P ≤ _
  linarith only [h]

#print axioms lower
#print axioms linear
#print axioms jensen
end Bounds562.Cubic
