import ErdosGraph3.SquaresBudget

/-!
# Summing over an arbitrary set of centres

The endpoint budget depends on the set T of possible
endpoints. The centres U need not be disjoint from T.
Taking U = T gives the ordinary estimate. Interchanging
the two sides of a bipartite graph gives two more estimates.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b c d : V}

variable [Fintype V]

variable {S T U : Finset V}

def paid (G : SimpleGraph V) (x y z : V) : ℕ :=
  if x ∈ joint G y z then price G y z else 0

lemma at_pair (G : SimpleGraph V) (U : Finset V) (y z : V) :
    ∑ x ∈ U, paid G x y z ≤ 2 := by
  unfold paid
  rw [← sum_filter,sum_const,smul_eq_mul]
  refine le_trans ?_ (price_budget G y z)
  exact Nat.mul_le_mul_right _ (card_le_card (fun _ he => (mem_filter.mp he).2))

lemma collect (G : SimpleGraph V) (U T : Finset V) :
    ∑ x ∈ U, ∑ y ∈ T, ∑ z ∈ T, paid G x y z ≤ 2*(#T)^2 := by
  rw [sum_comm]
  have r : ∀ y, ∑ x ∈ U, ∑ z ∈ T, paid G x y z ≤ ∑ _z ∈ T, 2 := by
    intro y
    rw [sum_comm]
    exact sum_le_sum (fun z _ => at_pair G U y z)
  exact (sum_le_sum fun y _ => r y).trans_eq (by
    simp only [sum_const,smul_eq_mul]
    ring)

lemma paid_neighbours (G : SimpleGraph V) (x : V) (T : Finset V) :
    (∑ y ∈ T, ∑ z ∈ T, paid G x y z) =
    ∑ y ∈ T ∩ ns G x, ∑ z ∈ T ∩ ns G x, price G y z := by
  have e : T ∩ ns G x = T.filter (fun y => x ∈ ns G y) := by
    ext y
    simp [adj_comm]
  rw [e]
  simp only [sum_filter,paid,joint,mem_inter,ite_and,Finset.sum_ite_irrel,sum_const_zero]

theorem paid_bound (h : ∀ x ∈ U, ns G x ⊆ T) :
    ∑ x ∈ U, charge G x ≤ 2*(#T)^2 := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (collect G U T)
  intro x hx
  rw [paid_neighbours,inter_eq_right.mpr (h x hx)]
  rfl

theorem energy (h : Intersects G) (t : ∀ x ∈ U, ns G x ⊆ T) :
    2*(∑ x ∈ U, (D G x)^2) ≤
      (∑ x ∈ U, (M G x)^2) + 2*(#T)^2 + 38*(∑ x ∈ U, D G x) := by
  have b := sum_le_sum (s := U) fun x _ => centre h x
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at b
  have := paid_bound t
  omega

#print axioms paid_bound
#print axioms energy
end Bounds766.Squares
