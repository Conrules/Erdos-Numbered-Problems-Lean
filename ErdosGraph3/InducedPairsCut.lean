import ErdosGraph3.InducedPairsAdjust

/-!
# Removing one or two vertices at a time

In an avoiding graph down to order k+2, find a vertex of
degree at most one or an adjacent pair of degree-two vertices.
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

def threshold (r : ℕ) := (11*(12*r+1)+4)*(109*(12*r+1))

/-- Induced subgraphs of all sufficiently large orders even with
an independent set of degree-two vertices. -/
theorem order (f : Floor G C 2) (s : Separated G C ∅) (n : #C < 2^r)
    (h : t ≤ #C) (p : threshold r ≤ t) :
    ∃ T ⊆ C, #T = t ∧ Floor G T 2 := by
  unfold threshold at p
  have m : 840*(12*r+1) ≤ #C := by nlinarith
  obtain ⟨X,a,b,u,W,v,w⟩ := after_removal f s m
  refine exact_order a b.ge h n (by omega) u w ?_
  exact (Nat.mul_le_mul (show 2*#X+#W+4 ≤ 11*(12*r+1)+4 by omega)
    (show 12*(r+#W)+1 ≤ 109*(12*r+1) by omega)).trans p

/-- One pendant vertex or a pair whose removal costs at most three
edges. In both cases at most three halves of an edge per vertex. -/
theorem cut (h : Avoids G S k) (n : #S < 2^r) (p : threshold r ≤ k+2)
    (i : k+2 ≤ #S) :
    ∃ T ⊆ S, #T < #S ∧ 2*#(edges G S)+3*#T ≤ 2*#(edges G T)+3*#S := by
  by_cases f : Floor G S 2
  · have v : ¬Separated G S ∅ := by
      intro s
      obtain ⟨T,b,c,e⟩ := order f s n i p
      exact h b c e
    unfold Separated at v
    push Not at v
    obtain ⟨x,a,_,y,b,_,e,l⟩ := v
    have j : y ∈ S.erase x := mem_erase.mpr ⟨e.ne',b⟩
    have w := Bounds667.remove G a
    have u := Bounds667.remove G j
    have q := Balls.gain (notMem_erase x S) e.symm
    rw [insert_erase a] at q
    have := card_erase_add_one a
    have := card_erase_add_one j
    exact ⟨(S.erase x).erase y,(erase_subset _ _).trans (erase_subset _ _),by omega,by omega⟩
  unfold Floor at f
  push Not at f
  obtain ⟨x,a,l⟩ := f
  have w := Bounds667.remove G a
  have := card_erase_add_one a
  exact ⟨_,erase_subset x S,by omega,by omega⟩

#print axioms order
#print axioms cut
end Bounds614.Series
