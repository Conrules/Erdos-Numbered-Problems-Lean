import ErdosGraph3.SplitMomentNet

/-!
# A crude terminal estimate on the cubic trace

The Frobenius bound controls the last duplication level
without any further upper tests.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

def hs (A : Matrix X Y ℝ) := ∑ i, ∑ j, A i j ^ 2

theorem hs_pos (A : Matrix X Y ℝ) : 0 ≤ hs A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem hs_eq (A : Matrix X Y ℝ) : hs A = trace (A * Aᵀ) := by
  simp only [prod_trace,hs,sq]

theorem hs_root (A : Matrix X Y ℝ) : hs (root A) = hs A := by
  rw [hs_eq,symm (root_psd A),root_sq,← hs_eq]

theorem hs_mul (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) :
    hs (A * B) ≤ hs A * hs B := by
  have h : hs B = ∑ j, ∑ k, B k j ^ 2 := sum_comm
  rw [h,hs,hs,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq univ (A i) (fun k => B k j)

theorem hs_square (A B : Matrix X Y ℝ) :
    trace (A * Bᵀ)^2 ≤ hs A * hs B := by
  rw [prod_trace]
  simpa only [Fintype.sum_prod_type,hs] using sum_mul_sq_le_sq_mul_sq
    (univ : Finset (X × Y)) (fun p => A p.1 p.2) (fun p => B p.1 p.2)

theorem frobenius (A : Matrix X Y ℝ) : T A ^ 2 ≤ hs A ^ 3 := by
  rw [T,← Matrix.mul_assoc]
  apply (hs_square _ _).trans
  have t := hs_mul (root A) A
  rw [hs_root] at t
  exact (mul_le_mul_of_nonneg_right t (hs_pos A)).trans_eq (by ring)

#print axioms hs_mul
#print axioms hs_square
#print axioms frobenius
end Bounds562.Cubic
