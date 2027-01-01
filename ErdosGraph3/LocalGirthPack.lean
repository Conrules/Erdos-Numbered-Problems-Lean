import ErdosGraph3.LocalGirthWalk

/-!
# Vertex and edge versions of the packing inequality

These are the combinatorial steps in the Moore bound. No
degree assumption has entered these two counts.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

theorem at_vertex (s : Sparse G S p) (l : 2*(k+1) ≤ p) (j : x ∈ S) :
    1 + (∑ y ∈ near G S x, ∑ i ∈ range (k+1), walks G S i x y) ≤ #S := by
  have a := assemble s l j (le_refl (near G S x)) j (fun y _ => branch_sub G S k x y)
  exact le_trans (Nat.add_le_add_left
    (sum_le_sum fun _ t => branch_bound s (by omega) (mem_near.mp t).1 (mem_near.mp t).2) 1) a

theorem at_edge (s : Sparse G S p) (l : 2*k+1 ≤ p)
    (i : x ∈ S) (j : y ∈ S) (e : G.Adj x y) :
    (∑ r ∈ range (k+1), walks G S r x y) +
      (∑ r ∈ range (k+1), walks G S r y x) ≤ #S := by
  have h := card_le_card
    (union_subset (branch_sub G S k x y) (branch_sub G S k y x))
  rw [card_union_of_disjoint (opposite s l e)] at h
  exact le_trans (Nat.add_le_add (branch_bound s (by omega) j e)
    (branch_bound s (by omega) i e.symm)) h
#print axioms at_vertex
#print axioms at_edge
end Bounds667.Growth
