import ErdosGraph3.WengerEndpoints

/-!
# Counting short paths by their middle edges

At an oriented edge with endpoint degrees i and j the two
continuations can be chosen independently in i−1 and j−1
ways. The extra unit represents the edge itself.
-/

noncomputable section
namespace Bounds766.Wenger
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {x y a b u v : V} {p q : V × V} {k n m t l : ℕ}

variable [Fintype V]

def units (i j : ℕ) := 1+(i-1)*(j-1)

lemma from_centre (G : SimpleGraph V) (a b : V) :
    (∑ x, ∑ y, step G x y a b) =
    if G.Adj a b then (D G a-1)*(D G b-1) else 0 := by
  by_cases e : G.Adj a b
  · rw [if_pos e]
    have h (x y : V) : step G x y a b =
        if x ∈ (ns G a).erase b then
          (if y ∈ (ns G b).erase a then 1 else 0) else 0 := by
      rw [step,← ite_and]
      simp only [Route,e,true_and,mem_erase,mem_ns]
      simp only [adj_comm,ne_comm,and_assoc,and_comm,and_left_comm]
    simp only [h,Finset.sum_ite_irrel,sum_const_zero]
    rw [← sum_filter,← sum_filter]
    have k (A : Finset V) : univ.filter (· ∈ A) = A := by ext; simp
    rw [k,k,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,
      card_erase_of_mem (mem_ns.mpr e),card_erase_of_mem (mem_ns.mpr e.symm)]
    rfl
  simp [step,Route,e]

lemma swap_blocks {I : Type*} [Fintype I] (f : I → I → I → I → ℕ) :
    (∑ x, ∑ y, ∑ a, ∑ b, f x y a b) = ∑ a, ∑ b, ∑ x, ∑ y, f x y a b := by
  have s : (∑ p : I × I, ∑ q : I × I, f p.1 p.2 q.1 q.2) =
      ∑ q : I × I, ∑ p : I × I, f p.1 p.2 q.1 q.2 := sum_comm
  simpa only [Fintype.sum_prod_type] using s

theorem centre (G : SimpleGraph V) :
    (∑ x, ∑ y, bill G x y) = ∑ a, ∑ b ∈ ns G a, units (D G a) (D G b) := by
  unfold bill
  simp only [sum_add_distrib]
  rw [swap_blocks,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib,ns,sum_filter]
  apply sum_congr rfl
  intro b _
  rw [from_centre,Leaf.indicator,units]
  split <;> simp

#print axioms from_centre
#print axioms centre
end Bounds766.Wenger
