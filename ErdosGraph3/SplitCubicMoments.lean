import ErdosGraph3.SplitCubicStack

/-!
# Cubic moments of sums of Gram matrices

We retain both a sum estimate and the sharper factor for a
subfamily with a common column Gram matrix.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {P Q : Matrix X X ℝ} {w : S → ℝ}

omit [Fintype X] [Fintype S] in
theorem psd_sum (P : S → Matrix X X ℝ) (h : ∀ i, (P i).PosSemidef) (D : Finset S) :
    (∑ i ∈ D, P i).PosSemidef :=
  (sum_nonneg (fun i _ => (h i).nonneg)).posSemidef

theorem moment_pos (p : P.PosSemidef) : 0 ≤ moment P := by
  have h := T_pos (CFC.sqrt P)
  rwa [as_moment,symm (CFC.sqrt_nonneg P).posSemidef,CFC.sqrt_mul_sqrt_self _ p.nonneg] at h

omit [Fintype S] in
theorem moment_sum (P : S → Matrix X X ℝ) (h : ∀ i, (P i).PosSemidef) (D : Finset S) :
    ∑ i ∈ D, moment (P i) ≤ moment (∑ i ∈ D, P i) := by
  induction D using Finset.induction_on with
  | empty => simp [moment]
  | @insert i D hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact le_trans (add_le_add_right ih _) (moment_add (h i) (psd_sum P h D))

theorem moment_smul (p : P.PosSemidef) (c : ℝ) (h : 0 ≤ c) :
    moment (c • P) = (√c)^3 * moment P := by
  have g : CFC.sqrt (c • P) = √c • CFC.sqrt P := by
    rw [CFC.sqrt_eq_iff _ _ (p.smul h).nonneg
      ((CFC.sqrt_nonneg P).posSemidef.smul (Real.sqrt_nonneg c)).nonneg,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt h,
      CFC.sqrt_mul_sqrt_self _ p.nonneg]
  rw [moment,g,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    moment,pow_succ,sq_sqrt h]
  ring

theorem gram_col (A : Matrix Y X ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [transpose_transpose] using gram Aᵀ

theorem moment_sub (P : S → Matrix X X ℝ) (h : ∀ i, (P i).PosSemidef) (D : Finset S) :
    moment (∑ i ∈ D, P i) ≤ moment (∑ i, P i) := by
  rw [← sum_sdiff (subset_univ D)]
  exact (le_add_of_nonneg_left (moment_pos (psd_sum P h _))).trans
    (moment_add (psd_sum P h _) (psd_sum P h _))

#print axioms moment_sub
#print axioms moment_sum
#print axioms moment_smul
#print axioms gram_col
end Bounds562.Cubic
