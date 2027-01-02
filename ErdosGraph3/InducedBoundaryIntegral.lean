import ErdosGraph3.InducedBoundaryPair

/-!
# The parity obstruction in the fourth interval

At the disputed order each class must weigh at least 2q+1. Adding
the root incidence makes this weight even. Rounding up in all nine
classes costs at least four incidences, but the root has at most three.
-/

noncomputable section
namespace Bounds614.Boundary
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {α β γ : Tag V} {I J' K' : Finset (Tag V)}

lemma minimum (p : Pairs F) (t : Tight F 3) (l : Long z F (4*q+3)) (a : 10 ≤ q)
    (w : weight z F ≤ 18*q+14) (i : α ∈ signatures F) :
    2*q+1 ≤ classWeight z F α := by
  obtain ⟨v,b⟩ := nine p t l a w
  have h := sum_le_sum fun β (j : β ∈ (signatures F).erase α) =>
    pair_bound p t l v b (by omega) i (mem_erase.mp j).2 (mem_erase.mp j).1.symm
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    sum_const,smul_eq_mul,card_erase_of_mem i,v] at h
  let s := ∑ β ∈ (signatures F).erase α, classWeight z F β
  have y : s + classWeight z F α = weight z F :=
    (sum_erase_add _ _ i).trans (cost_sum z F)
  change 8*(2*(4*q+3)) ≤ 8*classWeight z F α + s + 8*(2*(2*q+2)) at h
  omega

theorem integral_bound (p : Pairs F) (t : Tight F 3) (l : Long z F (4*q+3)) (a : 10 ≤ q) :
    18*q+15 ≤ weight z F := by
  by_contra! y
  have w : weight z F ≤ 18*q+14 := by omega
  obtain ⟨v,b⟩ := nine p t l a w
  have d := max_three p t (no_even l b (by omega)) v z
  have h (α) (i : α ∈ signatures F) : 2*q+2 ≤ classWeight z F α + inc (part F α) z := by
    have m := minimum p t l a w i
    have u := count_weight z (part F α)
    unfold classWeight at m ⊢
    omega
  have s := sum_le_sum h
  rw [sum_const,smul_eq_mul,v,sum_add_distrib,cost_sum,sum_inc] at s
  omega

theorem boundary_upper (g : Avoids G S k) (p : 3000 ≤ k) (h : 4*#S+8 = 13*k+1) :
    #(edges G S) ≤ target (#S) k + 3 := by
  by_contra! e
  obtain ⟨z,F,d,t,l,b⟩ := Window.threshold (r:=3) g p (by omega) (by omega)
  rw [show k = 4*(k/4)+3 by omega] at l
  have := integral_bound d t l (by omega)
  omega

#print axioms minimum
#print axioms integral_bound
#print axioms boundary_upper
end Bounds614.Boundary
