import ErdosGraph3.InducedTransitionSharp

/-!
# A uniform upper bound in the transition range

Bound twice the maximum number of missing edges by the larger
of the two construction terms, plus an explicit error of order
k times the logarithm of the number of vertices.
-/

noncomputable section
namespace Bounds614.Scale
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds614.Balls (minimum omitted)
variable {R W : Finset V}

/-- Two possible bounds. Only the second uses the order of the
clique, and its error is relative to n/k. -/
theorem alternatives (g : Avoids G S k) (n : #S < 2^r)
    (p : Series.threshold r ≤ k+2) (s : k+1 ≤ #S)
    (h : target (#S) k ≤ #(edges G S)) :
    2*#(edges G S) ≤ 3*#S + 2*degreeCut r*(k+1) ∨
    (#S ≤ 2*k*k ∧ k*(2*#(edges G S)) ≤ k*(2*target (#S) k+2)+48*(r+1)*#S) := by
  by_cases v : 2*#(edges G S) ≤ 3*#S + 2*degreeCut r*(k+1)
  · exact Or.inl v
  have b : 0 < r := by
    by_contra! l
    rw [show r = 0 by omega,pow_zero] at n
    omega
  obtain ⟨x,y⟩ := large b p
  obtain ⟨t,u,a,m⟩ := steps y
  obtain ⟨c,Y,i,j,d,_,e⟩ := remote g n p s h (lt_of_not_ge v) a
  have l := full i j d e n u (by omega)
  refine Or.inr ⟨c,?_⟩
  apply le_of_mul_le_mul_left _ u
  have o := Nat.mul_le_mul_left k l
  have w := Nat.mul_le_mul_right (#S) m
  nlinarith only [o,w]

def mainTerm (n k : ℕ) := max (2*target n k) (3*n)

theorem upper (g : Avoids G S k) (n : #S < 2^r)
    (p : Series.threshold r ≤ k+2) (s : k+1 ≤ #S)
    (h : target (#S) k ≤ #(edges G S)) :
    2*#(edges G S) ≤ mainTerm (#S) k + 2*degreeCut r*(k+1) := by
  rcases alternatives g n p s h with b|⟨v,w⟩
  · unfold mainTerm
    omega
  have a : 2*#(edges G S) ≤ 2*target (#S) k+2+96*(r+1)*k := by
    have l := Nat.mul_le_mul_left (48*(r+1)) v
    apply le_of_mul_le_mul_left _ (show 0 < k by unfold Series.threshold at p; nlinarith)
    nlinarith only [w,l]
  have b : 2+96*(r+1)*k ≤ 2*degreeCut r*(k+1) := by
    unfold degreeCut
    nlinarith
  unfold mainTerm
  omega

#print axioms alternatives
#print axioms upper
end Bounds614.Scale
