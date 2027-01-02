import ErdosGraph3.SplitCubicTriangle

/-!
# Row tensor squares and pointwise squares

Doubling one side of a kernel duplicates the entries of
each row. An extra scalar on the shared coordinate allows
arbitrary finite measures on the two sides.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

def dup (u : X → ℝ) (A : Matrix X Y ℝ) : Matrix X (Y × Y) ℝ :=
  Matrix.of fun i j => u i * A i j.1 * A i j.2

omit [Fintype X] [Fintype Y] in
theorem paired (u : X → ℝ) (v : Y → ℝ) (A : Matrix X Z ℝ) (B : Matrix Y Z ℝ)
    (i : X) (j : Y) :
    (dup u A * (dup v B)ᵀ) i j = u i * v j * (A * Bᵀ) i j ^ 2 := by
  simp only [Matrix.mul_apply,dup,of_apply,transpose_apply,Fintype.sum_prod_type,sq,
    Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  exact sum_congr rfl (fun k _ => by ring)

theorem dup_T (u : X → ℝ) (A : Matrix X Y ℝ) : T (dup u (root A)) = T (dup u A) := by
  apply T_eq
  ext i j
  rw [paired,paired,symm (root_psd A),root_sq]

theorem prod_trace (A B : Matrix X Y ℝ) :
    trace (A * Bᵀ) = ∑ i, ∑ j, A i j * B i j := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]

theorem T_sum (A : Matrix X Y ℝ) :
    T A = ∑ i, ∑ j, A i j * (root A * A) i j := by
  rw [T,← Matrix.mul_assoc,prod_trace]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

theorem mixed_entry (A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Y Z ℝ) :
    |∑ i, ∑ j, A i j * (U * Vᵀ) i j|^3 ≤ T A * T U * T V := by
  rw [← prod_trace,transpose_mul,transpose_transpose,← Matrix.mul_assoc,
    trace_mul_comm,← Matrix.mul_assoc]
  exact mixed A U V

#print axioms mixed_entry
#print axioms paired
#print axioms dup_T
#print axioms T_sum
end Bounds562.Cubic
