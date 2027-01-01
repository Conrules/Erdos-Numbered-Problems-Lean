import ErdosGraph3.ColexBoundary

/-!
# Erdős 545 for extensions of an almost complete core up to additive error

Allow a deficit d in the n-vertex core and t extra edges
overall. Assume t+d is at most n/128. The additional edges
can be distributed arbitrarily, including in separate
components. A purely additive error 2^(n/3) remains.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

variable [Fintype V] [DecidableRel G.Adj]

theorem near_clique (l : 180 ≤ n) (s : 128*(t+d) ≤ n) (w : #A ≤ n)
    (i : n.choose 2 ≤ (G.induce (A : Set V)).edgeSet.ncard+d)
    (h : G.edgeSet.ncard ≤ n.choose 2+t) (u : ∀ x, 0 < G.degree x) :
    (diagonalGraphRamsey G:ℝ) ≤ diag n + 2^((n:ℝ)/3) :=
  (shape_of_cost (A := A) (t := t+d) (by omega) u w).third l s (by omega)

theorem erdos_545_additive (l : 180 ≤ n) (s : 128*(t+d) ≤ n) (w : #A ≤ n)
    (i : n.choose 2 ≤ (G.induce (A : Set V)).edgeSet.ncard+d)
    (h : G.edgeSet.ncard = n.choose 2+t) (u : ∀ x, 0 < G.degree x) :
    (diagonalGraphRamsey G:ℝ) ≤ diagonalGraphRamsey (knPlusTEdges n t) + 2^((n:ℝ)/3) :=
  (near_clique l s w i h.le u).trans
    (add_le_add (Nat.cast_le.mpr (target_lower n t)) le_rfl)

theorem clique_range (l : 180 ≤ n) (s : 128*t ≤ n) (c : G.IsNClique n A)
    (h : G.edgeSet.ncard ≤ n.choose 2+t) (u : ∀ x, 0 < G.degree x) :
    diag n ≤ diagonalGraphRamsey G ∧
    (diagonalGraphRamsey G:ℝ) ≤ diag n + 2^((n:ℝ)/3) := by
  have v : n ≤ G.cliqueNum := c.card_eq ▸ c.isClique.card_le_cliqueNum
  exact ⟨clique_lower v,(shape_of_clique c.isClique c.card_eq h u).third l s (by omega)⟩

#print axioms near_clique
#print axioms erdos_545_additive
#print axioms clique_range
end Bounds545
