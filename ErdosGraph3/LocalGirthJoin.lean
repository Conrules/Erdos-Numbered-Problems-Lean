import ErdosGraph3.LocalGirthForest

/-!
# Joining two small sets of vertices

In the local forest, two overlapping sets with at least one
edge per vertex except the first have the same property after
taking their union. We retain a count before adding cross edges.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

def Spans (G : SimpleGraph V) (T : Finset V) := #T ≤ #(edges G T)+1

lemma edge_mono (G : SimpleGraph V) (i : A ⊆ B) : edges G A ⊆ edges G B := by
  intro E j
  exact mem_edges.mpr ⟨mem_powersetCard.mpr ⟨(edge_subset j).trans i,two j⟩,(mem_edges.mp j).2⟩

lemma edges_union (G : SimpleGraph V) (A B : Finset V) :
    edges G A ∪ edges G B ⊆ edges G (A ∪ B) :=
  union_subset (edge_mono G subset_union_left) (edge_mono G subset_union_right)

lemma edges_inter (G : SimpleGraph V) (A B : Finset V) :
    edges G A ∩ edges G B ⊆ edges G (A ∩ B) := by
  intro E i
  obtain ⟨a,b⟩ := mem_inter.mp i
  exact mem_edges.mpr ⟨mem_powersetCard.mpr
    ⟨subset_inter (edge_subset a) (edge_subset b),two a⟩,(mem_edges.mp a).2⟩

lemma Spans.join (s : Sparse G S p) (a : Spans G A) (b : Spans G B)
    (u : A ⊆ S) (l : #A ≤ p) (m : (A ∩ B).Nonempty) :
    #(A ∪ B) ≤ #(edges G A ∪ edges G B)+1 := by
  have x : A ∩ B ⊆ A := inter_subset_left
  have t := s (x.trans u) m ((card_le_card x).trans l)
  have v := card_union_add_card_inter A B
  have w := card_union_add_card_inter (edges G A) (edges G B)
  have c := card_le_card (edges_inter G A B)
  unfold Spans at a b
  omega

lemma Spans.merge (s : Sparse G S p) (a : Spans G A) (b : Spans G B)
    (u : A ⊆ S) (l : #A ≤ p) (m : (A ∩ B).Nonempty) : Spans G (A ∪ B) :=
  (a.join s b u l m).trans (Nat.add_le_add_right (card_le_card (edges_union G A B)) 1)

lemma Spans.grow (a : Spans G A) (i : x ∈ A) (j : y ∉ A) (e : G.Adj y x) :
    Spans G (insert y A) := by
  have v := increase i j e
  unfold Spans at *
  rw [card_insert_of_notMem j]
  omega
#print axioms Spans.join
#print axioms Spans.merge
#print axioms Spans.grow
end Bounds667.Growth
