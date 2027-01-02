import Mathlib.Algebra.BigOperators.Ring.Nat
import ErdosGraph3.InducedCyclesLow

/-!
# At most three groups per unit of excess

A group which is not even must use two vertices of degree at least
three, counted with incidence multiplicity. There are at most 6r
such incidences.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

variable {s : Set (Finset (Finset V))}

def high (F : Finset (Finset V)) := (nodes F).filter fun x => 3 ≤ inc F x

lemma high_cost (p : Pairs F) (t : Tight F r) : ∑ x ∈ high F, inc F x ≤ 6*r := by
  have a (x) (i : x ∈ nodes F) :
      (if 3 ≤ inc F x then inc F x else 0) + 6 ≤ 3 * inc F x := by
    have := t.low x i
    split <;> omega
  have b := sum_le_sum a
  rw [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,←mul_sum,count p,t.size] at b
  unfold high
  omega

lemma odd_nodes (p : Pairs J) (q : ¬ Euler J) :
    2 ≤ #((nodes J).filter fun x => Odd (inc J x)) := by
  have h := (even_sum_iff_even_card_odd (s:=nodes J) (inc J)).mp
    (show Even (∑ x ∈ nodes J, inc J x) from by rw [count p]; exact even_two_mul _)
  obtain ⟨x,v⟩ := not_forall.mp q
  have i : x ∈ nodes J := by
    by_contra l
    exact v (by rw [off l]; exact Even.zero)
  have l := card_pos.mpr (show ((nodes J).filter fun y => Odd (inc J y)).Nonempty from
    ⟨x,mem_filter.mpr ⟨i,Nat.not_even_iff_odd.mp v⟩⟩)
  obtain ⟨_,e⟩ := h
  omega

theorem two_high (p : Pairs F) (t : Tight F r) (q : ¬ Euler (part F s)) :
    2 ≤ ∑ x ∈ high F, inc (part F s) x := by
  let J := part F s
  let O := (nodes J).filter fun x => Odd (inc J x)
  have a : O ⊆ high F := by
    intro x i
    obtain ⟨j,v⟩ := mem_filter.mp i
    have l := nodes_sub (show J ⊆ F from part_sub) j
    refine mem_filter.mpr ⟨l,?_⟩
    have := t.low _ l
    by_contra! u
    exact Nat.not_even_iff_odd.mpr v (even_two_part (by omega : inc F x = 2) s)
  have b : #O ≤ ∑ x ∈ O, inc J x := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun _ i => pos.mpr (mem_filter.mp i).1
  exact (odd_nodes (p.sub part_sub) q).trans
    (b.trans (sum_le_sum_of_subset_of_nonneg a (fun _ _ _ => Nat.zero_le _)))

theorem few (p : Pairs F) (t : Tight F r)
    (q : ∀ s ∈ signatures F, ¬ Euler (part F s)) : #(signatures F) ≤ 3*r := by
  have u := sum_le_sum fun s j => two_high p t (q s j)
  rw [sum_const,smul_eq_mul,sum_comm,sum_congr rfl (fun x _ => sum_inc F x)] at u
  have := u.trans (high_cost p t)
  omega

#print axioms high_cost
#print axioms two_high
#print axioms few
end Bounds614.Cycles
