import ErdosGraph3.InducedBoundarySquare

/-!
# The extremal signature count forces maximum degree three

At the exceptional arithmetic boundary all nine classes are needed.
The incidence calculation is then sharp, leaving no vertex of degree four.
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

lemma max_three (p : Pairs F) (t : Tight F r)
    (b : ∀ α ∈ signatures F, ¬ Euler (part F α)) (v : #(signatures F) = 3*r)
    (z : V) : inc F z ≤ 3 := by
  have u := sum_le_sum fun α j => two_high p t (b α j)
  rw [sum_const,smul_eq_mul,v,sum_comm,sum_congr rfl (fun x _ => sum_inc F x)] at u
  change 3*r*2 ≤ ∑ x ∈ high F, inc F x at u
  by_contra! y
  have i := pos.mp (show 0 < inc F z by omega)
  have a (x) (j : x ∈ nodes F) :
      (if 3 ≤ inc F x then inc F x else 0) + 6 ≤ 3 * inc F x := by
    have := t.low _ j
    split <;> omega
  have w := sum_lt_sum a ⟨z,i,by rw [if_pos y.le]; omega⟩
  rw [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,←mul_sum,count p,t.size] at w
  unfold high at u
  omega

lemma nine (p : Pairs F) (t : Tight F 3) (l : Long z F (4*q+3)) (a : 10 ≤ q)
    (w : weight z F ≤ 18*q+14) :
    #(signatures F) = 9 ∧ (∀ α ∈ signatures F, classWeight z F α ≤ 2*q+2) := by
  have b (α) (i : α ∈ signatures F) : classWeight z F α ≤ 2*q+2 := by
    have := individual p t l i
    omega
  have v := few p t (no_even l b (by omega))
  have h := sum_le_sum b
  rw [cost_sum,sum_const,smul_eq_mul] at h
  have r := rank_four p ⟨t.active,t.size.ge⟩ l (H:=F) (fun _ j => j.sub)
  refine ⟨?_,b⟩
  by_contra y
  have := Nat.mul_le_mul_right (2*q+2) (by omega : #(signatures F) ≤ 8)
  omega

#print axioms max_three
#print axioms nine
end Bounds614.Boundary
