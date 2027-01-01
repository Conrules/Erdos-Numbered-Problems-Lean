import ErdosGraph3.LocalMooreBoundary

/-!
# Passing to the next order by deleting every vertex

An integer averaging test propagates caps. It also compares
two local clique exponents with different orders.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

theorem limit_sum (h : Limit G p r) (i : #S = p+1) :
    (p+1) * #(edges G S) ≤ 2 * #(edges G S) + (p+1)*r := by
  have v (x : V) (j : x ∈ S) : #(edges G S) ≤ deg G S x + r := by
    rw [← remove G j]
    exact Nat.add_le_add_left (h _ (by rw [card_erase_of_mem j,i,Nat.add_sub_cancel])) _
  have u := sum_le_sum v
  simpa only [sum_const,sum_add_distrib,handshake,smul_eq_mul,i] using u

theorem limit_next (h : Limit G p r) (a : 1 ≤ p) (b : (p+1)*r < (p-1)*(t+1)) :
    Limit G (p+1) t := by
  intro S i
  by_contra! v
  have j := Nat.mul_le_mul_left (p-1) (show t+1 ≤ #(edges G S) by omega)
  have e : (p+1) * #(edges G S) = 2 * #(edges G S) + (p-1) * #(edges G S) := by
    rw [← add_mul,show 2+(p-1)=p+1 by omega]
  have u := limit_sum h i
  rw [e] at u
  omega

theorem upper_next {q' : ℕ} (e : r+q = p.choose 2) (f : t+q' = (p+1).choose 2)
    (a : 1 ≤ p) (b : (p+1)*r < (p-1)*(t+1)) :
    c (p+1) q' ≤ c p q :=
  compare (transfer e f fun h => limit_next h a b)
#print axioms limit_sum
#print axioms limit_next
#print axioms upper_next
end Bounds667.Moore
