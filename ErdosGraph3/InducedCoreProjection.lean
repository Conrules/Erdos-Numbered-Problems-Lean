import ErdosGraph3.InducedCoreContract

/-!
# Counting edges after contraction

Every exterior vertex has at most one neighbour in A. Hence
identifying A preserves the number of edges not internal to A.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

lemma Remote.at_most (g : Remote G A B p) (j : 1 ≤ p) (h : x ∈ B) :
    deg G A x ≤ 1 := by
  by_contra! b
  apply g (singleton_subset_iff.mpr h) (singleton_nonempty _) (by simpa)
  intro y w
  obtain rfl := mem_singleton.mp w
  exact le_trans b (mono _ subset_union_left _)

lemma Remote.count (g : Remote G A B p) (j : 1 ≤ p) (d : Disjoint A B)
    (v : z ∉ B) :
    #(edges G (A ∪ B)) = #(edges G A)+#(edges (contract G A z) (insert z B)) := by
  let Q := contract G A z
  have b : Disjoint ({z} : Finset V) B := disjoint_singleton_left.mpr v
  have r : #(edges Q {z}) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using capacity Q {z})
  have w : ∑ x ∈ B, deg Q {z} x = ∑ x ∈ B, deg G A x := by
    refine sum_congr rfl fun x i => ?_
    rw [show Q = contract G A z from rfl,root_deg G A (show x ≠ z from fun h => v (h ▸ i))]
    have := g.at_most j i
    split <;> omega
  have e := across Q b
  rw [singleton_union,r,w,same_edges G A v] at e
  rw [across G d]
  change _ = _+#(edges Q (insert z B))
  omega

lemma contract_le (G : SimpleGraph V) (e : Disjoint A X) (v : z ∉ X) (l : x ≠ z) :
    deg (contract G A z) (insert z X) x ≤ deg G (A ∪ X) x := by
  have b : Disjoint ({z} : Finset V) X := disjoint_singleton_left.mpr v
  rw [←singleton_union,apart _ b,apart _ e,root_deg G A l,same_deg G A v l]
  split <;> omega

#print axioms Remote.at_most
#print axioms Remote.count
#print axioms contract_le
end Bounds614
