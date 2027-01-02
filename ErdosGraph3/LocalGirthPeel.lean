import ErdosGraph3.LocalGirthSplit

/-!
# From exact-order tests to an average-degree bound

Pass to a local forest by removing small isolated sets.
Then remove vertices of degree at most one until the two
Moore bounds apply. Each deletion respects the target.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

theorem edge_bound {S : Finset V} (h : Limit G p (p-1)) (a : Allow p k m)
    (b : 1 ≤ k) (l : 1 ≤ d) (w : p ≤ d+3) (v : #S ≤ m*d^k) :
    2 * #(edges G S) ≤ #S * (d+1) := by
  rcases S.eq_empty_or_nonempty with i|i
  · exact trivial_cap G (by simp [i])
  by_cases g : Sparse G S p
  · by_cases f : Floor G S 2
    · exact small_degree_bound a g f i b v
    unfold Floor at f
    push Not at f
    obtain ⟨x,j,r⟩ := f
    have t := edge_bound h a b l w ((card_le_card (erase_subset x S)).trans v)
    have e := remove G j
    have q := congrArg (fun z => z*(d+1)) (card_erase_add_one j)
    simp only [add_mul,one_mul] at q
    omega
  obtain ⟨T,j,r,c,f⟩ := isolate h g
  exact f.reduce j (by omega)
    (edge_bound h a b l w ((card_le_card sdiff_subset).trans v))
termination_by #S
decreasing_by
  · exact card_erase_lt_of_mem j
  rw [card_sdiff_of_subset j]
  have t := card_pos.mpr r
  have u := card_le_card j
  omega

theorem degree_sum (h : Limit G p (p-1)) (a : Allow p k m)
    (b : 1 ≤ k) (l : 1 ≤ d) (w : p ≤ d+3) (v : #S ≤ m*d^k) :
    ∑ x ∈ S, deg G S x ≤ #S * (d+1) := by
  rw [handshake]
  exact edge_bound h a b l w v
#print axioms edge_bound
#print axioms degree_sum
end Bounds667.Growth
