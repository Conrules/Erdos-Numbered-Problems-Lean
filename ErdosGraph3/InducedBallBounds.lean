import ErdosGraph3.InducedBallPeel
import ErdosGraph3.InducedAssemblyLeaves

/-!
# Bounds for Erdős 614 beyond the near-diagonal range

For k at least a specified multiple of log² n, the largest
possible number of missing edges is between the clique term
plus one edge per remaining vertex and the same term plus two
edges per remaining vertex.
-/

noncomputable section
namespace Bounds614.Balls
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

/-- Minimum required by Problem 614 and the corresponding
maximum in the complement. -/
def minimum (n k : ℕ) := sInf (Orders n k)
def omitted (n k : ℕ) := n.choose 2 - minimum n k

lemma feasible (l : k+1 ≤ n) : IsLeast (Orders n k) (minimum n k) := by
  obtain ⟨G,h,u⟩ := Assembly.realize (Assembly.base l)
  have a := capacity G univ
  rw [card_univ,Fintype.card_fin] at a
  have j : n.choose 2 - target n k ∈ Orders n k := orders_iff.mpr ⟨G,h,by omega⟩
  exact ⟨Nat.sInf_mem ⟨_,j⟩,fun _ i => Nat.sInf_le i⟩

lemma extremal (l : k+1 ≤ n) :
    ∃ G : SimpleGraph (Fin n), Avoids G univ k ∧ #(edges G univ) = omitted n k := by
  obtain ⟨G,h,u⟩ := orders_iff.mp (feasible l).1
  exact ⟨G,h,by unfold omitted; omega⟩

lemma realize_le (w : Assembly.Witness k n m) : m ≤ omitted n k := by
  obtain ⟨G,h,u⟩ := Assembly.realize w
  have a := capacity G univ
  rw [card_univ,Fintype.card_fin] at a
  have j : n.choose 2 - m ∈ Orders n k := orders_iff.mpr ⟨G,h,by omega⟩
  have q : minimum n k ≤ n.choose 2 - m := Nat.sInf_le j
  unfold omitted
  omega

theorem bounds (l : k+1 ≤ n) (b : n < 2^r) (p : threshold r ≤ k+2) :
    (k+1).choose 2 + (n-(k+1)) ≤ omitted n k ∧
    omitted n k ≤ (k+1).choose 2 + 2*(n-(k+1)) := by
  obtain ⟨G,h,u⟩ := extremal l
  refine ⟨realize_le (Assembly.base l),?_⟩
  simpa only [u,card_univ,Fintype.card_fin] using linear h (by simpa using b) p

theorem bounds_four (l : k+1 ≤ n) (b : n < 2^r) (p : threshold4 r ≤ k+2) :
    omitted n k ≤ (k+1).choose 2 + 3*(n-(k+1)) := by
  obtain ⟨G,h,u⟩ := extremal l
  simpa only [u,card_univ,Fintype.card_fin] using (peel_three h (by simpa using b) p).edges_le

/-- Bounds for the minimum edge count in the original problem. -/
theorem erdos614_bounds (l : k+1 ≤ n) (b : n < 2^r) (p : threshold r ≤ k+2) :
    ∃ m, IsLeast (Orders n k) m ∧
      n.choose 2 - ((k+1).choose 2 + 2*(n-(k+1))) ≤ m ∧
      m ≤ n.choose 2 - ((k+1).choose 2 + (n-(k+1))) := by
  obtain ⟨v,w⟩ := bounds l b p
  obtain ⟨G,_,a⟩ := orders_iff.mp (feasible l).1
  unfold omitted at v w
  exact ⟨_,feasible l,by omega,by omega⟩

#print axioms feasible
#print axioms extremal
#print axioms realize_le
#print axioms bounds
#print axioms bounds_four
#print axioms erdos614_bounds
end Bounds614.Balls
