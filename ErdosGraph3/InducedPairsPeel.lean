import ErdosGraph3.InducedPairsCut

/-!
# Three halves per extra vertex in the complement

Continue removing small sets until at most k+1 vertices remain.
The cost of losing an additional clique vertex is more than
covered by the difference in the clique terms.
-/

noncomputable section
namespace Bounds614.Series
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (branch branch_head branch_sub branch_tail branch_step assemble fan_size)
variable {o : V} {W R : Finset V}
open Bounds614.Balls (region zone reaches zone_sub full_degree advance route
  fill unchanged join_back users use_iff light)

theorem remainder {S : Finset V} (h : Avoids G S k) (n : #S < 2^r)
    (p : threshold r ≤ k+2) :
    ∃ T ⊆ S, #T ≤ k+1 ∧ 2*#(edges G S)+3*#T ≤ 2*#(edges G T)+3*#S := by
  by_cases i : #S ≤ k+1
  · exact ⟨S,Subset.refl _,i,le_rfl⟩
  obtain ⟨A,a,b,c⟩ := cut h n p (by omega)
  have u : Avoids G A k := fun _ j => h (j.trans a)
  obtain ⟨T,v,w,e⟩ := remainder u (b.trans n) p
  exact ⟨T,v.trans a,w,by omega⟩
termination_by #S
decreasing_by omega

theorem three_halves (h : Avoids G S k) (n : #S < 2^r) (p : threshold r ≤ k+2) :
    2*#(edges G S) ≤ 2*(k+1).choose 2 + 3*(#S-(k+1)) := by
  obtain ⟨T,_,v,e⟩ := remainder h n p
  have q := clique_loss v
  have u : 3 ≤ k := by unfold threshold at p; nlinarith
  have w := Nat.mul_le_mul_right (k+1-#T) u
  have := capacity G T
  omega

theorem erdos614_upper (l : k+1 ≤ n) (a : n < 2^r) (p : threshold r ≤ k+2) :
    2*Balls.omitted n k ≤ 2*(k+1).choose 2 + 3*(n-(k+1)) := by
  obtain ⟨G,h,e⟩ := Balls.extremal l
  simpa only [card_univ,Fintype.card_fin,e] using three_halves h (by simpa using a) p

#print axioms remainder
#print axioms three_halves
#print axioms erdos614_upper
end Bounds614.Series
