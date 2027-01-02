import ErdosGraph3.StarCubicProducts
import ErdosGraph3.StarCubicDetection

/-!
# A sharp component size obstruction at order 384

Add four to each incidence count inside the component.
The squared deviations have an exact expression in terms of
its size, and an order-64 component has uniform external counts.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


def shift (G : SimpleGraph V) [DecidableRel G.Adj] (i z : V) : ℝ :=
  hit G (cell G i) z + if z ∈ cell G i then 4 else 0

variable (h : Near G 19 3)
include h

theorem zero (u : j ∈ cell G i) : hit G (cell G i) j = 0 := by
  refine sum_eq_zero fun z q => ?_
  have n : ¬ G.Adj j z := fun a =>
    separated h a ((in_cell.mp u).symm.trans (in_cell.mp q))
  simp [M,n]

theorem first (i : V) :
    ∑ z, shift G i z = 24 * #(cell G i) := by
  simp only [shift,sum_add_distrib,h.hits,← sum_filter,filter_cell,
    sum_const,nsmul_eq_mul]
  push_cast
  ring

theorem second (i : V) :
    ∑ z, shift G i z ^ 2 = (#(cell G i):ℝ) * (#(cell G i) + 32) := by
  have t (z : V) : shift G i z ^ 2 =
      hit G (cell G i) z ^ 2 + if z ∈ cell G i then 16 else 0 := by
    by_cases v : z ∈ cell G i
    · norm_num [shift,v,zero h v]
    simp [shift,v]
  simp only [t,sum_add_distrib,moment h,← sum_filter,filter_cell,sum_const,nsmul_eq_mul]
  push_cast
  ring

theorem loss (i : V) :
    ∑ z, (shift G i z - #(cell G i)/16) ^ 2 =
      (#(cell G i):ℝ) * (64-#(cell G i)) / 2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,first h,second h,
    sum_const,nsmul_eq_mul,card_univ,h.size]
  push_cast
  ring

theorem size_le (i : V) : #(cell G i) ≤ 64 := by
  have t := loss h i
  have g := sum_nonneg (s := univ)
    (fun z _ => sq_nonneg (shift G i z - #(cell G i)/16))
  have l := cell_pos G i
  suffices (#(cell G i):ℝ) ≤ 64 by exact_mod_cast this
  nlinarith only [g,l,t]

theorem maximal (e : #(cell G i) = 64) (j : V) (u : j ∉ cell G i) :
    hit G (cell G i) j = 4 := by
  have t := single_le_sum (s := univ) (f := fun z => (shift G i z - #(cell G i)/16)^2)
    (fun z _ => sq_nonneg _) (mem_univ j)
  rw [loss h i,e] at t
  norm_num [shift,u] at t
  nlinarith only [t]
end Lift

#print axioms Lift.zero
#print axioms Lift.loss
#print axioms Lift.size_le
#print axioms Lift.maximal
end Bounds552.Cubic
