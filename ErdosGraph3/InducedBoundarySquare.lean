import ErdosGraph3.InducedBoundaryEquality

/-!
# Two arbitrary edges on a square

In a complete bipartite graph with parts of order three, any two edges
are contained in a complete subgraph on two vertices on each side.
-/

noncomputable section
namespace Bounds614.Boundary
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {α β γ : Tag V} {I J' K' : Finset (Tag V)}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667.Growth (edge_mono)
open Bounds667 (to_pair handshake)

lemma incidence (v : #(edges G A) = 0) (i : e ∈ edges G S) :
    #(A ∩ e) ≤ 1 := by
  by_contra! b
  have a : A ∩ e = e := eq_of_subset_of_card_le inter_subset_right (by rw [two i]; omega)
  have u : e ⊆ A := by
    intro x j
    exact (mem_inter.mp (show x ∈ A ∩ e by rwa [a])).1
  obtain ⟨x,_,y,_,l,rfl⟩ := edge_rep i
  have r : 0 < #(edges G A) := card_pos.mpr
    ⟨_,to_pair (u (by simp : x ∈ ({x,y} : Finset V))) (u (by simp : y ∈ ({x,y} : Finset V))) l⟩
  omega

lemma contain (v : #(edges G A) = 0) (i : e ∈ edges G S) (j : f ∈ edges G S) (t : #A = 3) :
    ∃ C, A ∩ (e ∪ f) ⊆ C ∧ C ⊆ A ∧ #C = 2 := by
  have a := incidence v i
  have b := incidence v j
  have := card_union_le (A ∩ e) (A ∩ f)
  exact exists_subsuperset_card_eq inter_subset_left
    (by rw [inter_union_distrib_left]; omega) (by omega)

lemma zero_sub (v : #(edges G A) = 0) (i : C ⊆ A) : #(edges G C) = 0 := by
  have := card_le_card (edge_mono G i)
  omega

lemma Grid.count (h : Grid G A B) (i : C ⊆ A) (j : D ⊆ B) :
    #(edges G (C ∪ D)) = #D * #C := by
  have b (x) (u : x ∈ D) : deg G C x = #C :=
    (card_le_card (filter_subset _ _)).antisymm (contained (Subset.refl _)
      (fun y t => h.full x (j u) y (i t)))
  rw [across _ (h.disj.mono i j),zero_sub h.first i,zero_sub h.last j,
    sum_congr rfl b,sum_const,smul_eq_mul,zero_add,zero_add]

theorem Grid.square (h : Grid G A B) (i : e ∈ edges G (A ∪ B))
    (j : f ∈ edges G (A ∪ B)) :
    ∃ J ⊆ edges G (A ∪ B), e ∈ J ∧ f ∈ J ∧ #J = 4 ∧ Dense J 0 := by
  obtain ⟨C,u,m,c⟩ := contain h.first i j h.left
  obtain ⟨D,v,n,d⟩ := contain h.last i j h.right
  have a : e ∪ f ⊆ C ∪ D := by
    intro x q
    have t := union_subset (edge_subset i) (edge_subset j) q
    exact mem_union.mpr ((mem_union.mp t).imp (fun b => u (mem_inter.mpr ⟨b,q⟩))
      (fun b => v (mem_inter.mpr ⟨b,q⟩)))
  have b : #(edges G (C ∪ D)) = 4 := by rw [h.count m n,c,d]
  have y (l : Finset V) (k : l ∈ edges G (A ∪ B)) (t : l ⊆ e ∪ f) :
      l ∈ edges G (C ∪ D) :=
    Bounds667.mem_edges.mpr ⟨mem_powersetCard.mpr ⟨t.trans a,two k⟩,
      (Bounds667.mem_edges.mp k).2⟩
  have := card_union_le C D
  have := card_le_card (graph_nodes G (C ∪ D))
  exact ⟨_,edge_mono G (union_subset_union m n),y e i subset_union_left,y f j subset_union_right,
    b,card_pos.mp (by omega),by omega⟩

#print axioms incidence
#print axioms Grid.count
#print axioms Grid.square
end Bounds614.Boundary
