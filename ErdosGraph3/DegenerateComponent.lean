import ErdosGraph3.DegenerateExcess
import ErdosGraph3.DegenerateDisjoint

/-!
# Exact Ramsey number with a tight clique component

In the setting of Erdős 545 assume the graph contains K_n.
Check just the connected component meeting that clique.
If it uses at most one extra edge per extra vertex, its
Ramsey number and that of the whole graph are bounded by
R(n,n). The clique gives equality for the whole graph.
Other components are unrestricted apart from the original
edge budget and absence of isolated vertices.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


open Bounds87
variable [Fintype V] [DecidableRel G.Adj]

theorem tight (p : 524288 ≤ n) (c : G.IsNClique n A)
    (l : t < n) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard ≤ n.choose 2+t)
    (i : A ⊆ P) (j : Separate G P) (r : Rooted G A P)
    (h : edges G P ≤ n.choose 2 + #(P \ A)) :
    diagonalGraphRamsey G = RamseyGaps.diag n := by
  obtain ⟨v,q,w⟩ := allocation c l u b i
  obtain ⟨y,o⟩ := count j r i
  have z : edges G A = n.choose 2 := inside_clique c.isClique c.card_eq
  have g : Pattern G A (P \ A) :=
    ⟨sdiff_disjoint.symm,by rw [c.card_eq];omega,o (by rw [z];exact h)⟩
  have e : A ∪ (P \ A) = P := by
    ext x
    simp only [mem_union,mem_sdiff]
    by_cases k : x ∈ A
    · exact iff_of_true (.inl k) (i k)
    simp [k]
  refine Nat.le_antisymm (separate_edges p c.card_eq g ?_ v ?_)
    (clique_lower (c.card_eq ▸ c.isClique.card_le_cliqueNum))
  · rwa [e]
  rw [e]
  exact q.trans l.le

theorem component_exact (p : 524288 ≤ n) (c : G.IsNClique n A)
    (l : t < n) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t)
    (h : edges G (component G A) ≤ n.choose 2 + #(component G A \ A)) :
    diagonalGraphRamsey G = RamseyGaps.diag n :=
  tight p c l u b.le (subset_component G A) (separate_component G A)
    (rooted_component G A) h

theorem erdos_545_component (p : 524288 ≤ n) (c : G.IsNClique n A)
    (l : t < n) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t)
    (h : edges G (component G A) ≤ n.choose 2 + #(component G A \ A)) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) :=
  (component_exact p c l u b h).le.trans (target_lower n t)

#print axioms tight
#print axioms component_exact
#print axioms erdos_545_component
end Bounds545.Sparse
