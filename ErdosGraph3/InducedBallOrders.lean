import ErdosGraph3.InducedBallAdjust

/-!
# Prescribed orders with minimum degree two

Every graph of minimum degree three has an induced subgraph
of each order from an explicit O(log² n) threshold up to n.
The constant improves for minimum degree four.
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

/-- A quadratic threshold in a strict upper bound for log₂ of the order. -/
def threshold (r : ℕ) := (5*(6*r+1)+4)*(19*(6*r+1))

theorem order_three (f : Floor G C 3) (n : #C < 2^r) (h : t ≤ #C)
    (p : threshold r ≤ t) : ∃ T ⊆ C, #T = t ∧ Floor G T 2 := by
  unfold threshold at p
  have m : 40*(6*r+1) ≤ #C := by nlinarith
  obtain ⟨X,a,b,u,W,v,w⟩ := options f m
  refine exact_order a b.ge h n (by omega) u w ?_
  exact (Nat.mul_le_mul (show 2*#X+#W+4 ≤ 5*(6*r+1)+4 by omega)
    (show 6*(r+#W)+1 ≤ 19*(6*r+1) by omega)).trans p

def threshold4 (r : ℕ) := max (85*(6*r+1)) ((2*(6*r+1)+4)*(6*r+1))

theorem order_four (f : Floor G C 4) (n : #C < 2^r) (h : t ≤ #C)
    (p : threshold4 r ≤ t) : ∃ T ⊆ C, #T = t ∧ Floor G T 2 := by
  obtain ⟨l,m⟩ := max_le_iff.mp p
  obtain ⟨X,a,b,u,w⟩ := options_four f (l.trans h)
  refine exact_order a b.ge h n (by omega) u w ?_
  simpa only [b,card_empty,add_zero] using m

theorem erdos614_subgraph (G : SimpleGraph (Fin n)) (f : ∀ v, 3 ≤ G.degree v)
    (h : n < 2^r) (p : threshold r ≤ t) (u : t ≤ n) :
    ∃ T : Finset (Fin n), #T = t ∧ ∀ x : T, 2 ≤ (G.induce (T : Set (Fin n))).degree x := by
  have b : Floor G univ 3 := by
    intro v _
    have z : deg G univ v = G.degree v := by
      rw [← card_neighborFinset_eq_degree]
      apply congrArg Finset.card
      ext y
      simp [mem_near]
    exact z.symm ▸ f v
  obtain ⟨T,_,w,e⟩ := order_three b (by simpa using h) (by simpa using u) p
  exact ⟨T,w,fun x => (induced G T x).symm ▸ e x.val x.property⟩

#print axioms order_three
#print axioms order_four
#print axioms erdos614_subgraph
end Bounds614.Balls
