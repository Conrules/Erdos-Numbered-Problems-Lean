import ErdosGraph3.InducedMetricRank

/-!
# Weights of small pieces under a total length constraint

If deleting some edges still leaves three more edges than vertices,
those deleted edges together cost less than k when twice the total is below 11k.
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

lemma Lower.dense (l : Lower w F k) (p : Pairs F) (i : J ⊆ F) (h : Dense J 0) :
    2*k ≤ mass w J := by
  obtain ⟨L,u,d⟩ := h.circuit (p.sub i)
  exact (l (show Row F L from ⟨u.trans i,d.euler,d.1⟩)).trans (mass_le _ u)

lemma small_piece (p : Pairs F) (l : Lower w F k) (b : 2*mass w F < 11*k)
    (u : H ⊆ F) (d : Dense H 3) : mass w (F \ H) < k := by
  have m := Metric.rank_four (p.sub u) d (l.sub u)
  have a : mass w (F \ H) + mass w H = mass w F := sum_sdiff u
  omega

lemma short_edge (p : Pairs F) (d : Dense F 4) (l : Lower w F k)
    (b : 2*mass w F < 11*k) (i : e ∈ F) : w e < k := by
  have m := Metric.rank_four (p.sub (erase_subset e F)) (d.drop (r:=3) p i)
    (l.sub (erase_subset _ _))
  have a : mass w (F.erase e) + w e = mass w F := sum_erase_add _ w i
  omega

lemma mass_join (w : Finset V → ℕ) (d : Disjoint E F) :
    mass w (E ∪ F) = mass w E + mass w F := sum_union d

lemma nodes_join (E F : Finset (Finset V)) : nodes (E ∪ F) = nodes E ∪ nodes F := by
  ext x
  simp only [mem_nodes,mem_union]
  grind

lemma nodes_small {U : Finset V} : nodes F ⊆ U ↔ ∀ e ∈ F, e ⊆ U := by
  constructor
  · exact fun a _ i => (in_nodes i).trans a
  intro h x i
  obtain ⟨e,j,b⟩ := mem_nodes.mp i
  exact h _ j b

lemma nodes_single (e : Finset V) : nodes {e} = e := by simp [nodes]

#print axioms Lower.dense
#print axioms small_piece
#print axioms short_edge
#print axioms nodes_join
end Bounds614.Metric
