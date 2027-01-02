import ErdosGraph3.StarCubicHarmonic

/-!
# Exact counts for a defect component

Summing a column of the squared adjacency matrix over
one defect component gives every row sum. A second summation
computes the mixed moments for arbitrary pairs of components.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


theorem row {m : ℕ} (h : Near G m 3) (i j : V) :
    ∑ z, M G i z * hit G (cell G j) z =
      (#(cell G j):ℝ) + if i ∈ cell G j then (m:ℝ)-3 else 0 := by
  have p := congrArg (fun X => X * E G) h.sq
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,J_E,D_E h,mul_assoc] at p
  have a := congrFun (congrFun p i) j
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.mul_apply] at a
  simp only [Matrix.smul_apply,smul_eq_mul,J_apply,A_E,column G i j,← mul_assoc,
    ← sum_mul] at a
  have r := cell_pos G j
  split_ifs at a ⊢ <;> field_simp at a <;> linarith only [a]

theorem sum_prod (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ z, hit G S z * hit G T z =
      ∑ i ∈ S, ∑ z, M G i z * hit G T z := by
  rw [Finset.sum_comm (s := S) (t := univ)]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul]
  simp [hit,M,G.adj_comm z]

theorem moment {m : ℕ} (h : Near G m 3) (i : V) :
    ∑ z, hit G (cell G i) z ^ 2 =
      (#(cell G i):ℝ) * (#(cell G i) + ((m:ℝ)-3)) := by
  simp only [sq]
  rw [sum_prod]
  rw [sum_congr rfl (fun z hz => (row h z i).trans (by rw [if_pos hz])),
    sum_const,nsmul_eq_mul]

theorem mixed {m : ℕ} (h : Near G m 3) (u : i ∉ cell G j) :
    ∑ z, hit G (cell G i) z * hit G (cell G j) z =
      (#(cell G i):ℝ) * #(cell G j) := by
  rw [sum_prod]
  have ne (z : V) (hz : z ∈ cell G i) : z ∉ cell G j := by
    intro a
    exact u (by rw [same a,← same hz]; exact self _ _)
  rw [sum_congr rfl (fun z hz => (row h z j).trans (by rw [if_neg (ne z hz),add_zero])),
    sum_const,nsmul_eq_mul]

end Lift

#print axioms Lift.row
#print axioms Lift.moment
#print axioms Lift.mixed
end Bounds552.Cubic
