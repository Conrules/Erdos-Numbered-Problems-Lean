import ErdosGraph3.SplitCubicOrtho

/-!
# A matrix form of the Bessel remainder

The deficit in the column Gram inequality is the average
column Gram matrix of the residual. This exact identity avoids
completing an orthogonal family.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {P Q : Matrix X X ℝ} {w : S → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {f : I → S → ℝ}

def pool (B : I → Matrix Y X ℝ) := ∑ i, (B i)ᵀ * B i

omit [DecidableEq I] in
theorem pool_psd (B : I → Matrix Y X ℝ) : (pool B).PosSemidef :=
  psd_sum _ (fun i => gram_col (B i)) _

omit [Fintype X] in
theorem subtract (w : S → ℝ) (A B : S → Matrix Y X ℝ) :
    average w (A-B) = average w A - cross w A B - (cross w B A - cross w B B) := by
  simp only [average,cross,Pi.sub_apply,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,
    smul_sub,Finset.sum_sub_distrib]
  abel

theorem remainder (h : Ortho w f) (A : S → Matrix Y X ℝ) :
    average w A = pool (fun i => coeff w (f i) A) +
      average w (A-combine f (fun i => coeff w (f i) A)) := by
  let B := fun i => coeff w (f i) A
  have p : cross w (combine f B) A = pool B := cross_coeff w f B A
  have q : cross w A (combine f B) = pool B := by
    rw [← cross_swap,p,symm (pool_psd B)]
  have r : cross w (combine f B) (combine f B) = pool B := by
    rw [cross_coeff]
    simp only [extract h B,pool]
  change average w A = pool B + average w (A-combine f B)
  rw [subtract,p,q,r,sub_self,sub_zero,add_sub_cancel]

theorem pool_bound (u : ∀ s, 0 ≤ w s) (v : ∑ s, w s = 1)
    (h : Ortho w f) (A : S → Matrix Y X ℝ) :
    moment (pool (fun i => coeff w (f i) A)) ≤ ∑ s, w s * T (A s) := by
  apply le_trans _ (jensen u v A)
  rw [remainder h A]
  exact (le_add_of_nonneg_right (moment_pos (average_psd u _))).trans
    (moment_add (pool_psd _) (average_psd u _))

#print axioms remainder
#print axioms pool_bound
end Bounds562.Cubic
