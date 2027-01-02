import ErdosGraph3.InducedBallOrders

/-!
# An edge bound when the forbidden order grows

Peel a vertex of degree at most two at every stage until
only k+1 vertices remain. A second bound has a smaller
threshold at the cost of one extra edge per deletion.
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

/-- Avoidance forces low degree on every set down to order k+2. -/
def Peel (G : SimpleGraph V) (S : Finset V) (k d : ℕ) :=
  ∀ ⦃A⦄, A ⊆ S → k+2 ≤ #A → ¬Floor G A (d+1)

lemma peel_two (h : Avoids G S k) (n : #S < 2^r) (p : threshold r ≤ k+2) :
    Peel G S k 2 := by
  intro A i a f
  obtain ⟨T,b,c,e⟩ := order_three f ((card_le_card i).trans_lt n) a p
  exact h (b.trans i) c e

lemma peel_three (h : Avoids G S k) (n : #S < 2^r) (p : threshold4 r ≤ k+2) :
    Peel G S k 3 := by
  intro A i a f
  obtain ⟨T,b,c,e⟩ := order_four f ((card_le_card i).trans_lt n) a p
  exact h (b.trans i) c e

theorem Peel.edges_le {S : Finset V} (h : Peel G S k d) :
    #(edges G S) ≤ (k+1).choose 2 + d*(#S-(k+1)) := by
  by_cases b : #S ≤ k+1
  · exact (capacity _ _).trans ((Nat.choose_le_choose _ b).trans (Nat.le_add_right _ _))
  have v := h (Subset.refl _) (by omega)
  unfold Floor at v
  push Not at v
  obtain ⟨x,i,f⟩ := v
  have t : Peel G (S.erase x) k d := fun _ a => h (a.trans (erase_subset _ _))
  have q := t.edges_le
  have w := Bounds667.remove G i
  have s := card_erase_add_one i
  rw [show #S-(k+1) = #(S.erase x)-(k+1)+1 by omega,mul_add,mul_one]
  omega
termination_by #S
decreasing_by exact card_erase_lt_of_mem i

theorem linear (h : Avoids G S k) (n : #S < 2^r) (p : threshold r ≤ k+2) :
    #(edges G S) ≤ (k+1).choose 2 + 2*(#S-(k+1)) :=
  (peel_two h n p).edges_le

#print axioms peel_two
#print axioms peel_three
#print axioms Peel.edges_le
#print axioms linear
end Bounds614.Balls
