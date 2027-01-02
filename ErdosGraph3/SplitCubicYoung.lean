import ErdosGraph3.SplitCubicPositive
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# An elementary trace version of Young's inequality

Trace cyclicity turns the squares of the differences of two
positive matrices into a supporting linear inequality for the
cubic trace. No simultaneous diagonalization is required.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

theorem square (A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Y Z ℝ) :
    trace (Uᵀ * A * V)^2 ≤ form A U * form Aᵀ V := by
  have h : discrim (form A U) (2*trace (Uᵀ * A * V)) (form Aᵀ V) ≤ 0 :=
    discrim_le_zero (fun x => by linarith only [scaled A U V x 1])
  unfold discrim at h
  linarith only [h]

variable {P Q : Matrix X X ℝ}

theorem difference (p : P.PosSemidef) (q : Q.PosSemidef) :
    2*trace (Q * (P * P)) ≤ trace (P * (P * P)) + trace (P * (Q * Q)) := by
  have h := pos_trace p (P-Q)
  simp only [transpose_sub,symm p,symm q,Matrix.sub_mul,Matrix.mul_sub,trace_sub] at h
  have l : trace (P * (P * Q)) = trace (Q * (P * P)) := trace_mul_cycle' _ _ _
  have r : trace (P * (Q * P)) = trace (Q * (P * P)) := by
    rw [trace_mul_comm,Matrix.mul_assoc]
  linarith only [h,l,r]

theorem young (p : P.PosSemidef) (q : Q.PosSemidef) :
    3*trace (P * (Q * Q)) ≤ trace (P * (P * P)) + 2*trace (Q * (Q * Q)) := by
  linarith only [difference p q,difference q p]

theorem support (p : P.PosSemidef) (A : Matrix X Y ℝ) :
    3*trace (P * (A * Aᵀ)) ≤ trace (P * (P * P)) + 2*T A := by
  simpa only [root_sq,T] using young p (root_psd A)

#print axioms square
#print axioms difference
#print axioms young
#print axioms support
end Bounds562.Cubic
