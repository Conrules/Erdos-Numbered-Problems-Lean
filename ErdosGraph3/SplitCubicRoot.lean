import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic trace for finite kernels

This starts a matrix treatment of Section 2.2 of the proposed
argument for Erdős 564 in Alweiss, Hexagon 2612.02598v2. We use
positive square roots of Gram matrices and block dilations. The
matrices may be rectangular and need not have full rank.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

def root (A : Matrix X Y ℝ) := CFC.sqrt (A * Aᵀ)

def T (A : Matrix X Y ℝ) := trace (root A * (A * Aᵀ))

theorem gram (A : Matrix X Y ℝ) : (A * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A

theorem root_psd (A : Matrix X Y ℝ) : (root A).PosSemidef :=
  (CFC.sqrt_nonneg _).posSemidef

theorem root_sq (A : Matrix X Y ℝ) : root A * root A = A * Aᵀ :=
  CFC.sqrt_mul_sqrt_self _ (gram A).nonneg

omit [Fintype X] in
theorem symm {P : Matrix X X ℝ} (p : P.PosSemidef) : Pᵀ = P := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (show Pᴴ = P from p.isHermitian)

theorem pos_trace {P : Matrix X X ℝ} (p : P.PosSemidef) (B : Matrix X Y ℝ) :
    0 ≤ trace (P * (B * Bᵀ)) := by
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (p.conjTranspose_mul_mul_same B).trace_nonneg

theorem T_pos (A : Matrix X Y ℝ) : 0 ≤ T A := pos_trace (root_psd A) A

theorem T_eq {A : Matrix X Y ℝ} {B : Matrix X Z ℝ} (h : A * Aᵀ = B * Bᵀ) : T A = T B := by
  simp only [T,root,h]

#print axioms root_sq
#print axioms pos_trace
#print axioms T_pos
end Bounds562.Cubic
