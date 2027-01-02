import ErdosGraph3.InducedMetricSplit

/-!
# Counting a two-edge path and its shortcut

Replacing a two-edge path by a fresh edge between the endpoints
removes one edge and one vertex without changing the excess.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

lemma star_count (b : x ∉ nodes H) (q : x ∉ S) (i : S.Nonempty) :
    #(H ∪ spokes x S) = #H+#S ∧
    #(nodes (H ∪ spokes x S)) = #(nodes H ∪ S)+1 := by
  have t : nodes H ∪ insert x S = insert x (nodes H ∪ S) := by
    ext u
    simp only [mem_union,mem_insert]
    tauto
  rw [card_union_of_disjoint (apart_spokes S b),spoke_card,nodes_join,
    spoke_nodes x i,t,card_insert_of_notMem (by simp [b,q])]
  trivial

lemma inserted (a : S ∉ H) :
    #(insert S H) = #H+1 ∧ nodes (insert S H) = nodes H ∪ S := by
  rw [card_insert_of_notMem a]
  refine ⟨rfl,?_⟩
  rw [←union_singleton,nodes_join,nodes_single]

lemma star_dense (b : x ∉ nodes H) (q : x ∉ S) (a : S ∉ H) (v : #S = 2) :
    Dense (H ∪ spokes x S) r ↔ Dense (insert S H) r := by
  obtain ⟨c,j⟩ := star_count b q (card_pos.mp (by omega))
  obtain ⟨y,f⟩ := inserted a
  simp only [Cycles.Dense,←card_pos,c,j,y,f]
  omega

lemma sub_dense (b : x ∉ nodes H) (q : x ∉ S) (v : #S = 2)
    (d : Dense (H ∪ spokes x S) (r+1)) (h : 0 < r) : Dense H r := by
  obtain ⟨c,j⟩ := star_count b q (card_pos.mp (by omega))
  have := card_le_card (show nodes H ⊆ nodes H ∪ S from subset_union_left)
  have := d.2
  exact ⟨card_pos.mp (by omega),by omega⟩

#print axioms star_count
#print axioms inserted
#print axioms star_dense
#print axioms sub_dense
end Bounds614.Metric
