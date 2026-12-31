import ErdosGraph3.RainbowAPCount
import Mathlib.Order.Interval.Finset.Nat

/-!
# Retaining the extra width of the interior diagonals

The two halves are counted from opposite ends of the
interval. The sum of the distances of r different integers
from one end is at least r(r−1)/2.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

variable {n m b h u v d e k : ℕ} {x y z w : Fin n} {S T : Finset ℕ}

lemma left_count (a : m ≤ b) (l : d ≤ h) (w : h ≤ m) :
    #(starts m b h d) = m-h+d := by
  have r : starts m b h d = Ico (h-d) m := by
    ext k
    rw [mem_starts,mem_Ico]
    omega
  rw [r,Nat.card_Ico]
  omega

lemma right_count (z : b ≤ m+1) (l : h < d) (w : d < b) :
    #(starts m b h d) = h+1+(b-1-d) := by
  have r : starts m b h d = range (h+b-d) := by
    ext k
    rw [mem_starts,mem_range]
    omega
  rw [r,card_range]
  omega

lemma rank_bound (S : Finset ℕ) : #S^2 ≤ 2*(∑ i ∈ S, i) + #S := by
  have w (x : ℕ) : (∑ y ∈ S, if y < x then 1 else 0) ≤ x := by
    rw [← card_filter]
    exact (card_le_card (show S.filter (fun y => y < x) ⊆ range x from
      fun y h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range x)
  have a (x y : ℕ) : (if y < x then 1 else 0) + (if x < y then 1 else 0) +
      (if y = x then 1 else 0) = 1 := by split_ifs <;> omega
  have t := sum_congr (s₁ := S) rfl fun x _ => sum_congr (s₁ := S) rfl fun y _ => a x y
  have e : (∑ x ∈ S, ∑ y ∈ S, if y = x then 1 else 0) = #S := by
    rw [sum_const_nat (m := 1) (fun x h => by rw [sum_ite_eq',if_pos h]),mul_one]
  simp only [sum_add_distrib] at t
  rw [sum_comm (f := fun x y => if x < y then (1:ℕ) else 0),e] at t
  simp only [sum_const,smul_eq_mul,mul_one,← sq] at t
  have b := sum_le_sum (s := S) fun i _ => w i
  omega

lemma reflected_rank (a : S ⊆ range b) :
    #S^2 ≤ 2*(∑ i ∈ S, (b-1-i)) + #S := by
  have p : Set.InjOn (fun i => b-1-i) (↑S : Set ℕ) := by
    intro i u j v e
    have h := mem_range.mp (a u)
    have k := mem_range.mp (a v)
    change b-1-i = b-1-j at e
    omega
  have t := rank_bound (S.image (fun i => b-1-i))
  rwa [card_image_of_injOn p,sum_image p] at t

#print axioms left_count
#print axioms right_count
#print axioms rank_bound
#print axioms reflected_rank
end Bounds810.AP
