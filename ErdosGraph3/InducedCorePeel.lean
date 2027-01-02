import ErdosGraph3.InducedCoreCounts

/-!
# Minimum degree and the cost of a deficit in order

Maximize the induced edge count plus d times the number of
omitted vertices. The estimate compares the result with a clique.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

/-- Choose a dense set without specifying an order for peeling. -/
theorem select_core (G : SimpleGraph V) (S : Finset V) (d : ℕ) :
    ∃ C ⊆ S, Floor G C d ∧ #(edges G S) + d*#C ≤ #(edges G C) + d*#S := by
  let f (C : Finset V) := #(edges G C) + d*(#S-#C)
  obtain ⟨C,e,h⟩ := exists_max_image S.powerset f
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have q := mem_powerset.mp e
  have u := card_le_card q
  refine ⟨C,q,?_,?_⟩
  · intro x i
    have m := h _ (mem_powerset.mpr ((erase_subset x C).trans q))
    have v : #S-#(C.erase x) = #S-#C+1 := by have := card_erase_add_one i; omega
    simp only [f,v,mul_add,mul_one] at m
    have w := Bounds667.remove G i
    omega
  have j := h S (mem_powerset.mpr (Subset.refl _))
  simp only [f,tsub_self,mul_zero,add_zero] at j
  have l := congrArg (d*·) (Nat.sub_add_cancel u)
  rw [mul_add] at l
  omega

lemma twice (a : ℕ) : 2*a.choose 2 + a = a*a := by
  have y := Nat.descFactorial_eq_factorial_mul_choose a 2
  rw [Nat.factorial_two,Nat.descFactorial_succ,Nat.descFactorial_one] at y
  rw [←y,Nat.sub_mul,one_mul]
  exact Nat.sub_add_cancel (by nlinarith)

lemma clique_loss (i : c ≤ k+1) :
    2*c.choose 2 + k*(k+1-c) ≤ 2*(k+1).choose 2 := by
  have w := Nat.mul_le_mul_left k i
  rw [Nat.mul_sub]
  have u := Nat.mul_le_mul_left c i
  nlinarith [twice c,twice (k+1),Nat.sub_add_cancel w]

#print axioms select_core
#print axioms clique_loss
end Bounds614
