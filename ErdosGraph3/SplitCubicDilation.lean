import ErdosGraph3.SplitCubicRoot

/-!
# The absolute value of a symmetric block dilation

The absolute value has the two Gram square roots on the
diagonal. Commuting it with the original matrix interchanges
the two roots without choosing singular vectors.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

theorem block_psd {P : Matrix X X ℝ} {Q : Matrix Y Y ℝ}
    (p : P.PosSemidef) (q : Q.PosSemidef) :
    (fromBlocks P 0 0 Q).PosSemidef := by
  have f := gram (fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q))
  simpa only [fromBlocks_transpose,transpose_zero,fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    symm (CFC.sqrt_nonneg P).posSemidef,symm (CFC.sqrt_nonneg Q).posSemidef,
    CFC.sqrt_mul_sqrt_self _ p.nonneg,CFC.sqrt_mul_sqrt_self _ q.nonneg] using f

def dil (A : Matrix X Y ℝ) := fromBlocks 0 A Aᵀ 0

omit [Fintype X] [Fintype Y] in
theorem self (A : Matrix X Y ℝ) : IsSelfAdjoint (dil A) := by
  simp only [IsSelfAdjoint,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
    dil,fromBlocks_transpose,transpose_zero,transpose_transpose]

theorem abs_dil (A : Matrix X Y ℝ) :
    CFC.abs (dil A) = fromBlocks (root A) 0 0 (root Aᵀ) := by
  rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _)
    (block_psd (root_psd A) (root_psd Aᵀ)).nonneg,(self A).star_eq]
  simp only [dil,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,root_sq,transpose_transpose]

theorem intertwine (A : Matrix X Y ℝ) : root A * A = A * root Aᵀ := by
  have h := (Commute.refl (dil A)).cfcAbs_left
    (show Commute (dil A) (star (dil A)) by rw [(self A).star_eq])
  rw [abs_dil] at h
  have e := h.eq
  simp only [dil,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at e
  exact (fromBlocks_inj.mp e).2.1

theorem T_transpose (A : Matrix X Y ℝ) : T Aᵀ = T A := by
  rw [T,T,transpose_transpose,← Matrix.mul_assoc (root A),intertwine,
    Matrix.mul_assoc A,trace_mul_comm A,Matrix.mul_assoc]

#print axioms block_psd
#print axioms abs_dil
#print axioms intertwine
#print axioms T_transpose
end Bounds562.Cubic
