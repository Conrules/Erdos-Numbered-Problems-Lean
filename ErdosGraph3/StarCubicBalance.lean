import ErdosGraph3.StarCubicProject

/-!
# Balance and correlation of distinct components

The two directed neighbour counts satisfy a balance equation.
A shifted cross product then gives a necessary inequality for
each pair of component sizes and their neighbour counts.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


theorem by_cell {m : ℕ} (h : Near G m 3) (i j : V) :
    ∑ z ∈ cell G i, hit G (cell G j) z =
      (#(cell G i):ℝ) * hit G (cell G j) i := by
  rw [sum_congr rfl (fun z a => hits_same h a j),sum_const,nsmul_eq_mul]

theorem balance {m : ℕ} (h : Near G m 3) (i j : V) :
    (#(cell G i):ℝ) * hit G (cell G j) i =
      (#(cell G j):ℝ) * hit G (cell G i) j := by
  rw [← by_cell h i j,← by_cell h j i,hit_comm]

variable (h : Near G 19 3)
include h

theorem product (u : i ∉ cell G j) :
    ∑ z, shift G i z * shift G j z =
      (#(cell G i):ℝ) * (#(cell G j) + 8 * hit G (cell G j) i) := by
  have t (z : V) : shift G i z * shift G j z =
      hit G (cell G i) z * hit G (cell G j) z +
      (if z ∈ cell G i then 4 * hit G (cell G j) z else 0) +
      (if z ∈ cell G j then 4 * hit G (cell G i) z else 0) := by
    by_cases a : z ∈ cell G i
    · have b : z ∉ cell G j := fun v =>
        u (by rw [same v,← same a]; exact self _ _)
      simp [shift,a,b,add_mul]
    by_cases b : z ∈ cell G j
    · simp [shift,a,b,mul_add,mul_comm (4:ℝ)]
    simp [shift,a,b]
  simp only [t,sum_add_distrib,mixed h u,← sum_filter,filter_cell,← mul_sum,
    by_cell h,← balance h i j]
  ring

theorem centered (u : i ∉ cell G j) :
    ∑ z, (shift G i z - #(cell G i)/16) * (shift G j z - #(cell G j)/16) =
      (#(cell G i):ℝ) * (16 * hit G (cell G j) i - #(cell G j)) / 2 := by
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,product h u,
    first h,sum_const,nsmul_eq_mul,card_univ,h.size]
  push_cast
  ring

theorem pair_bound (u : i ∉ cell G j) :
    (#(cell G i):ℝ) * (16 * hit G (cell G j) i - #(cell G j)) ^ 2 ≤
      #(cell G j) * (64 - #(cell G i):ℝ) * (64 - #(cell G j)) := by
  have t := sum_mul_sq_le_sq_mul_sq univ (fun z => shift G i z - #(cell G i)/16)
    (fun z => shift G j z - #(cell G j)/16)
  rw [centered h u,loss h i,loss h j] at t
  apply le_of_mul_le_mul_left _ (cell_pos G i)
  linarith only [t]
end Lift

#print axioms Lift.balance
#print axioms Lift.centered
#print axioms Lift.pair_bound
end Bounds552.Cubic
