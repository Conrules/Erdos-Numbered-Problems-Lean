import ErdosGraph3.LocalPropagationExpansion
import ErdosGraph3.LocalSphereCount

/-!
# Trading an extra test vertex for extra required edges

Summing the local requirement over all deletions gives an
integer gain when increasing the order from p to p+1.
This works even if no graph of a given size passes the test.
-/

noncomputable section
namespace Bounds667.Increments
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Propagation (saving sigma positive converges)
open Sphere (endpoint steps)
open scoped Topology

theorem average (g : LocallyDense p q G) (a : 1 ≤ p) (t : #S = p+1) :
    (p+1)*q ≤ (p-1)*#(edges G S) := by
  have u (x : V) (i : x ∈ S) : deg G S x + q ≤ #(edges G S) := by
    rw [← Bounds667.remove G i]
    refine Nat.add_le_add_left ?_ _
    rw [card_edges]
    exact g _ (by rw [card_erase_of_mem i,t,Nat.add_sub_cancel])
  have v := sum_le_sum u
  rw [sum_add_distrib,handshake,sum_const,sum_const,smul_eq_mul,smul_eq_mul,t,
    show p+1 = 2+(p-1) by omega,add_mul,add_mul] at v
  rw [show p+1 = 2+(p-1) by omega,add_mul]
  omega

theorem gain (g : LocallyDense p q G) (a : 1 ≤ p) (h : (p-1)*d < 2*q) :
    LocallyDense (p+1) (q+(d+1)) G := by
  intro S t
  rw [← card_edges]
  by_contra! l
  have w := (average g a t).trans (Nat.mul_le_mul_left (p-1)
    (show #(edges G S) ≤ q+d by omega))
  rw [show p+1 = 2+(p-1) by omega,add_mul,mul_add] at w
  omega

theorem diagonal (a : 1 ≤ p) (h : (p-1)*d < 2*q) :
    c (p+1) (q+(d+1)) ≤ c p q := by
  apply Moore.compare
  intro n
  rcases lt_or_ge (H p q n) n with l|l
  · obtain ⟨G,g,t⟩ := H_witness l
    exact H_upper (gain g a h) t
  exact (H_le _ _ _).trans l

#print axioms average
#print axioms gain
#print axioms diagonal
end Bounds667.Increments
