import ErdosGraph3.StarCubicTable
import ErdosGraph3.StarCubicTotals

/-!
# Eliminating components of order 54

Subtract the row sum from the diagonal count to get a
nonnegative integer sum. For order 54 the diagonal would
be 60 modulo four, contrary to the required value 70.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


variable (h : Near G 19 3)
include h

omit h in
lemma picked_left (i j : V) : toCell G i (pick i (cell G j)) = toCell G i j := by
  rw [toCell,toCell,picked i (show cell G j ∈ parts G from
    mem_image_of_mem _ (mem_univ _))]

lemma picked_right (i j : V) : toCell G (pick i (cell G j)) i = toCell G j i := by
  apply transfer_deg h
  have e := picked i (show cell G j ∈ parts G from mem_image_of_mem _ (mem_univ _))
  have q := self G (pick i (cell G j))
  rwa [e] at q

theorem excess (i : V) :
    ∑ S ∈ parts G, (toCell G i (pick i S) * toCell G (pick i S) i -
      toCell G i (pick i S)) + 20 = #(cell G i) + 16 := by
  have a (j : V) : toCell G i j * toCell G j i - toCell G i j + toCell G i j =
      toCell G i j * toCell G j i := by
    by_cases u : toCell G i j = 0
    · simp [u]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (witness h (Nat.pos_of_ne_zero u)).rev)
  rw [← tot h i,← sum_add_distrib]
  simp_rw [a]
  exact diag h i

theorem budget (i j : V) :
    toCell G i j * toCell G j i + 4 ≤ #(cell G i) + toCell G i j := by
  have p := single_le_sum (s := parts G)
    (f := fun S => toCell G i (pick i S) * toCell G (pick i S) i - toCell G i (pick i S))
    (fun _ _ => Nat.zero_le _) (mem_image_of_mem (cell G) (mem_univ j))
  rw [picked_left,picked_right h] at p
  have z := excess h i
  omega

theorem no54 (i : V) : #(cell G i) ≠ 54 := by
  intro a
  let d (j : V) := if toCell G i j * toCell G j i = 3 * toCell G i j then 0 else 1
  have t (j : V) : toCell G i j * toCell G j i = 3 * toCell G i j + 4 * d j := by
    by_cases u : toCell G i j = 0
    · simp [d,u]
    have v := witness h (Nat.pos_of_ne_zero u)
    rw [a] at v
    have f := v.fifty_four
    unfold d
    split <;> omega
  have v := diag h i
  simp only [t,sum_add_distrib,← mul_sum,tot h,a] at v
  omega

end Lift

#print axioms Lift.excess
#print axioms Lift.budget
#print axioms Lift.no54
end Bounds552.Cubic
