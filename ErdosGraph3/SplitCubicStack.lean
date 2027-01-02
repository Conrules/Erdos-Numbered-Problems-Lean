import ErdosGraph3.SplitCubicCycle

/-!
# Superadditivity under row stacking

Testing the stacked matrix with the direct sum of the individual
Gram roots gives a one-sided bound on its cubic trace. This is
the comparison needed for a family of signed coefficients.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

theorem diagonal_trace (P : Matrix X X ℝ) (B : Matrix X Y ℝ)
    (C : Matrix Y X ℝ) (Q : Matrix Y Y ℝ) :
    trace (fromBlocks P B C Q) = trace P + trace Q := by
  simp only [trace,diag_apply,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂]

theorem stack (A : Matrix X Z ℝ) (B : Matrix Y Z ℝ) :
    T A + T B ≤ T (fromRows A B) := by
  have h := support (block_psd (root_psd A) (root_psd B)) (fromRows A B)
  simp only [transpose_fromRows,fromRows_mul_fromCols,fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,root_sq,diagonal_trace] at h
  unfold T at *
  linarith only [h]

def moment (P : Matrix X X ℝ) := trace (CFC.sqrt P * P)

theorem as_moment (A : Matrix X Y ℝ) : T A = moment (Aᵀ * A) := by
  rw [← T_transpose A,T,root,transpose_transpose]
  rfl

theorem moment_add {P Q : Matrix X X ℝ} (p : P.PosSemidef) (q : Q.PosSemidef) :
    moment P + moment Q ≤ moment (P+Q) := by
  have h := stack (CFC.sqrt P) (CFC.sqrt Q)
  simp only [as_moment,transpose_fromRows,fromCols_mul_fromRows,
    symm (CFC.sqrt_nonneg P).posSemidef,symm (CFC.sqrt_nonneg Q).posSemidef,
    CFC.sqrt_mul_sqrt_self _ p.nonneg,CFC.sqrt_mul_sqrt_self _ q.nonneg] at h
  exact h

#print axioms stack
#print axioms as_moment
#print axioms moment_add
end Bounds562.Cubic
