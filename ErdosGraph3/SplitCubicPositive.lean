import ErdosGraph3.SplitCubicDilation

/-!
# A positive block matrix and a mixed trace bound

Positivity of the absolute value plus the dilation gives a
quadratic inequality for any two extra rectangular matrices
with the same column space.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

theorem block (A : Matrix X Y ℝ) :
    (fromBlocks (root A) A Aᵀ (root Aᵀ)).PosSemidef := by
  have h : 0 ≤ CFC.abs (dil A) + dil A := by
    rw [CFC.abs_add_self _ (self A),two_smul]
    exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)
  rw [abs_dil,dil,fromBlocks_add,add_zero,zero_add,zero_add,add_zero] at h
  exact h.posSemidef

def form (A : Matrix X Y ℝ) (B : Matrix X Z ℝ) :=
  trace (Bᵀ * root A * B)

theorem form_eq (A : Matrix X Y ℝ) (B : Matrix X Z ℝ) :
    form A B = trace (root A * (B * Bᵀ)) := by
  rw [form,← Matrix.mul_assoc (root A),trace_mul_comm (root A * B),Matrix.mul_assoc]

theorem form_pos (A : Matrix X Y ℝ) (B : Matrix X Z ℝ) :
    0 ≤ form A B := by rw [form_eq]; exact pos_trace (root_psd _) B

theorem quadratic (A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Y Z ℝ) :
    0 ≤ form A U + 2 * trace (Uᵀ * A * V) + form Aᵀ V := by
  have h := ((block A).conjTranspose_mul_mul_same (fromRows U V)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial,transpose_fromRows,fromCols_mul_fromBlocks,
    fromCols_mul_fromRows,Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,trace_add] at h
  have e : trace (Vᵀ * Aᵀ * U) = trace (Uᵀ * A * V) := by
    rw [← trace_transpose,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,
      Matrix.mul_assoc]
  unfold form
  linarith only [h,e]

theorem scaled (A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Y Z ℝ) (x y : ℝ) :
    0 ≤ x^2 * form A U + 2*x*y * trace (Uᵀ * A * V) + y^2 * form Aᵀ V := by
  have h := quadratic A (x • U) (y • V)
  simp only [form,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul] at h
  unfold form
  linarith only [h]

#print axioms block
#print axioms form_pos
#print axioms quadratic
#print axioms scaled
end Bounds562.Cubic
