import ErdosGraph3.TriangleChoicesLog

/-!
# A common-neighbour cap for Erdős 667

A cap of strictly fewer than p common neighbours for every
distinct pair is equivalent to excluding K₂,ₚ. First relate
the cap to a bound of fewer than 2p edges on p+2 vertices.
-/

noncomputable section
namespace Bounds667.Pair
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Square (NoTri)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

def Cap (G : SimpleGraph V) (p : ℕ) :=
  ∀ ⦃x y : V⦄, x ≠ y → ∀ S, #(near G S x ∩ near G S y) < p

lemma Cap.mono (h : Cap G p) (w : J ≤ G) : Cap J p := by
  intro x y e S
  have a (x) : near J S x ⊆ near G S x :=
    fun _ i => mem_near.mpr ⟨(mem_near.mp i).1,w (mem_near.mp i).2⟩
  exact lt_of_le_of_lt (card_le_card (inter_subset_inter (a x) (a y))) (h e S)

lemma Cap.book (h : Cap G p) (S : Finset V) : Bounds159.Weight.Book G S p :=
  fun _ _ _ _ e => h e.ne S

lemma cap_of_limit (h : Limit G (p+2) r) (v : r < 2*p) : Cap G p :=
  fun _ _ e _ => h.pair v e

lemma no_edges (g : NoTri G) (v : ∀ y ∈ B, G.Adj x y) : #(edges G B) = 0 := by
  by_contra! t
  obtain ⟨E,i⟩ := card_pos.mp (Nat.pos_of_ne_zero t)
  obtain ⟨y,a,z,b,c,_⟩ := edge_rep i
  exact g (v y a) c (v z b)
#print axioms Cap.mono
#print axioms Cap.book
#print axioms cap_of_limit
#print axioms no_edges
end Bounds667.Pair
