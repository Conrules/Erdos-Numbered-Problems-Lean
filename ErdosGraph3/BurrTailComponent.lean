import ErdosGraph3.BurrTailOne
import ErdosGraph3.BurrTailExact

/-!
# One extra cycle through two vertices of the main clique

In addition to a rooted forest, the clique component can
use one extra edge if some vertex outside the clique sees
two members of it. This permits a triangle on a core edge
followed by arbitrary attached trees. The other components
remain unrestricted under the original edge budget.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


open Bounds87 Sparse
variable [Fintype V] [DecidableRel G.Adj]

theorem component_two (p : 524288 ≤ n) (c : G.IsNClique n A)
    (l : t < n) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t)
    (q : x ∉ A) (d : 2 ≤ Bounds567.deg G A x)
    (h : edges G (component G A) ≤ n.choose 2 + #(component G A \ A) + 1) :
    diagonalGraphRamsey G = RamseyGaps.diag n := by
  let P := component G A
  have i : A ⊆ P := subset_component G A
  have j : Separate G P := separate_component G A
  obtain ⟨y,w⟩ := card_pos.mp (show 0 < #(Bounds567.near G A x) from
    lt_of_lt_of_le (by decide : 0 < 2) d)
  obtain ⟨k,e⟩ := Bounds567.mem_near.mp w
  have v : x ∈ P := by
    by_contra m
    exact j y (i k) x m e.symm
  obtain ⟨m,a,f⟩ := allocation c l u b.le i
  have z : edges G A = n.choose 2 := inside_clique c.isClique c.card_eq
  have g := one i j (rooted_component G A) (mem_sdiff.mpr ⟨v,q⟩) d
    (by rw [z]; exact h) (by rw [z,c.card_eq];omega)
  have o : A ∪ (P \ A) = P := by
    ext r
    simp only [mem_union,mem_sdiff]
    by_cases r' : r ∈ A
    · exact iff_of_true (.inl r') (i r')
    simp [r']
  refine Nat.le_antisymm (separate (by omega : 128 ≤ n) c.card_eq g ?_
    (of_edges (t := n) ?_) (m.trans_lt (bits_lt n)) (automatic p))
    (clique_lower (c.card_eq ▸ c.isClique.card_le_cliqueNum))
  · rwa [o]
  rw [o]
  exact a.trans l.le

theorem erdos_545_two (p : 524288 ≤ n) (c : G.IsNClique n A)
    (l : t < n) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t)
    (q : x ∉ A) (d : 2 ≤ Bounds567.deg G A x)
    (h : edges G (component G A) ≤ n.choose 2 + #(component G A \ A) + 1) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) :=
  (component_two p c l u b q d h).le.trans (target_lower n t)

#print axioms component_two
#print axioms erdos_545_two
end Bounds545.Bridge
