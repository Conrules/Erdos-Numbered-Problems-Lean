import ErdosGraph3.InducedTransitionCluster

/-!
# Two alternatives for a graph competing with the clique

After the paired deletions, peel the remainder once more at
a threshold proportional to the logarithm. If this leaves any
vertices, recover a large dense set and protect it at full scale.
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

/-- Above the branch based on the parity constructions, the graph
must have a dense region covering most of the forbidden order. -/
theorem alternative (g : Avoids G S k) (n : #S < 2^r)
    (p : Series.threshold r ≤ k+2) (s : k+1 ≤ #S)
    (h : target (#S) k ≤ #(edges G S))
    (v : 3*#S + 2*degreeCut r*(k+1) < 2*#(edges G S)) :
    #S ≤ 2*k*k ∧ ∃ X ⊆ S, #X ≤ k+1 ∧ 6*(k+1-#X) ≤ k ∧ Floor G X 121 := by
  have b : 0 < r := by
    by_contra! l
    rw [show r = 0 by omega,pow_zero] at n
    omega
  obtain ⟨T,i,a,j⟩ := Series.remainder g n p
  obtain ⟨A,u,f,q⟩ := select_core G T (degreeCut r)
  have w := Nat.mul_le_mul_left (degreeCut r) a
  have t : A.Nonempty := by
    by_contra! e
    have x := capacity G A
    rw [e,card_empty,show Nat.choose 0 2 = 0 by decide] at x
    rw [e] at q
    rw [mul_assoc 2] at v
    omega
  exact cluster g n (large b p).1 s h (by omega) (u.trans i) ((card_le_card u).trans a) t f

theorem remote (g : Avoids G S k) (n : #S < 2^r)
    (p : Series.threshold r ≤ k+2) (s : k+1 ≤ #S)
    (h : target (#S) k ≤ #(edges G S))
    (v : 3*#S + 2*degreeCut r*(k+1) < 2*#(edges G S)) (a : 12*l ≤ k) :
    #S ≤ 2*k*k ∧ ∃ Y ⊆ S, Y.Nonempty ∧ #Y ≤ k+1 ∧
      6*(k+1-#Y) ≤ k ∧ Remote G Y (S \ Y) l := by
  obtain ⟨w,X,i,b,d,f⟩ := alternative g n p s h v
  obtain ⟨T,u,e,q⟩ := Wide.three_pass f
  obtain ⟨Y,c,m,z,y⟩ := Window.protected_core (r:=l) g i b u q (by omega)
  exact ⟨w,Y,c,card_pos.mp (by omega),z,by omega,y⟩

#print axioms alternative
#print axioms remote
end Bounds614.Scale
