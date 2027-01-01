import ErdosGraph3.ChromaRamseyCore
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Edge bounds on critical sets

The critical subgraph has minimum degree at least k when
its chromatic number is k+1. We retain its order and edge
count for later Ramsey estimates.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

lemma local_degree (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = #(S.filter (G.Adj v)) := by
  rw [← card_neighborFinset_eq_degree,
    ← card_map (f := Function.Embedding.subtype (· ∈ (S : Set V)))]
  congr 1
  ext z
  rw [Finset.mem_map,mem_filter]
  constructor
  · rintro ⟨u,i,rfl⟩
    exact ⟨u.property,by rwa [mem_neighborFinset] at i⟩
  rintro ⟨i,j⟩
  exact ⟨⟨z,i⟩,by rw [mem_neighborFinset];exact j,rfl⟩

lemma induced_sum (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, #(S.filter (G.Adj v)) = 2 * #(G.induce (S : Set V)).edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges,← sum_attach]
  exact sum_congr (by ext; simp) fun v _ => (local_degree v).symm

lemma Critical.core_edges (g : Critical G S k) :
    #S*k ≤ 2 * #(G.induce (S : Set V)).edgeFinset := by
  rw [← induced_sum]
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum (s := S) (f := fun _ => k) fun v i => g.degree i)

variable [Fintype V]

lemma Critical.total (g : Critical G S k) : #S*k ≤ 2 * #G.edgeFinset := by
  refine g.core_edges.trans (Nat.mul_le_mul_left _ ?_)
  rw [edgeFinset_card,edgeFinset_card]
  exact Fintype.card_le_of_embedding (Copy.induce G (S : Set V)).mapEdgeSet

theorem Critical.sparse (g : Critical G S k) (p : 0 < k)
    (h : 2 * #G.edgeFinset ≤ (k+1+d)*k) : #S ≤ k+1+d :=
  Nat.le_of_mul_le_mul_right (g.total.trans h) p

#print axioms local_degree
#print axioms induced_sum
#print axioms Critical.core_edges
#print axioms Critical.total
#print axioms Critical.sparse
end Bounds87
