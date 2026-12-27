import ErdosGraph3.LatinFill

/-!
# Charging the artificial diagonal only to the two chosen rows

The cost in the completed matrix need only account for defects
of two Latin rows, so passing to actual edges loses at most 2d.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
    {p : V} {d : ℕ} {L : I → I → I}

private theorem one (u : Around U p d) (c : V → V → I)
    (L : I → I → I) (i : I) (x : V) :
    rowCost c L U i x ≤ (∑ j, ∑ z ∈ U j, diff (fill c p) x z (L i j)) + 1 := by
  let f := fun z : V => if x = z then (1:ℕ) else 0
  have small : (∑ j, ∑ z ∈ U j, f z) ≤ 1 := by
    rw [u.sum]
    simp [f]
    split <;> decide
  apply le_trans _ (Nat.add_le_add_left small _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have cost_eq : errors c L U i x j =
      ∑ z ∈ U j, if ¬ (x ≠ z ∧ c x z = L i j) then (1:ℕ) else 0 := by
    simp only [errors,wrong,sum_boole,Nat.cast_id]
  rw [cost_eq,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases e : x = z
  · subst z
    simp [f]
  · simp only [f,fill,diff,if_neg e,e,ne_eq,not_false_eq_true,true_and]
    split_ifs <;> simp_all

theorem row_bound (u : Around U p d) (c : V → V → I) (L : I → I → I) (i : I) :
    defects c L U U i ≤ (∑ j, gap (d^2) (entries (fill c p) U) L i j) + d := by
  apply (sum_le_sum (s := U i) (fun x _ => one u c L i x)).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,u.size,sum_comm]
  simp only [cell_cost u.toGroups,le_refl]

theorem diagonal_bound (h : Balanced c d) (u : Around U p d)
    (best : Top (entries (fill c p) U) L) :
    2*d^6 ≤ totalCopies c + d^4 * (price (d^2) (entries (fill c p) U) L + 2*d) := by
  let P := price (d^2) (entries (fill c p) U) L
  by_cases small : P + 2*d < 2*d^2
  · have square := square_of_low (fill_margins h u) best
      (show P + 0 < 2*d^2 by omega)
    obtain ⟨i,j,ne,f,g,a,b,sep⟩ := twin square
    have le := block_bound square a b sep u.size u.size c
    let w := fun i => ∑ j, gap (d^2) (entries (fill c p) U) L i j
    have t : w i + w j ≤ P := by
      have v : ∑ k ∈ ({i,j} : Finset I), w k ≤ ∑ k, w k :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      rw [sum_insert (show i ∉ ({j} : Finset I) by simp [ne]),sum_singleton] at v
      exact v
    have l : defects c L U U i + defects c L U U j ≤ P + 2*d := by
      have x : defects c L U U i ≤ w i + d := row_bound u c L i
      have y : defects c L U U j ≤ w j + d := row_bound u c L j
      omega
    change 2*d^6 ≤ totalCopies c + d^4 * (P + 2*d)
    linarith only [le,located_le c (U i) (U j),Nat.mul_le_mul_left (d^4) l]
  · apply le_trans _ (Nat.le_add_left _ _)
    change 2*d^6 ≤ d^4*(P+2*d)
    linarith only [Nat.mul_le_mul_left (d^4) (le_of_not_gt small)]

#print axioms diagonal_bound
end Bounds811.Latin
