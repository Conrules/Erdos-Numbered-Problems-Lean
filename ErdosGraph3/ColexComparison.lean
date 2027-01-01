import ErdosGraph3.ColexSeparate
import ErdosGraph3.ColexTarget

/-!
# Exact comparison under a local Ramsey gap

For a nearly complete core missing d edges, the exact
comparison follows from a gap of relative size (t+d)/n.
A counterexample in this range would force the opposite
strict inequality for the off-diagonal Ramsey number.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma Room.mono (a : Room n r) (h : b ≤ r) : Room n b :=
  (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ h)).trans a

theorem target_exact (l : 180 ≤ n) (s : 128*t ≤ n) (a : Room n t) :
    diagonalGraphRamsey (knPlusTEdges n t) = RamseyGaps.diag n :=
  Nat.le_antisymm ((target_shape n t).gap l s (by omega) a) (target_lower n t)

variable [Fintype V] [DecidableRel G.Adj]

theorem erdos_545_gap (l : 180 ≤ n) (s : 128*(t+d) ≤ n) (w : #A ≤ n)
    (i : n.choose 2 ≤ (G.induce (A : Set V)).edgeSet.ncard+d)
    (h : G.edgeSet.ncard = n.choose 2+t) (u : ∀ x, 0 < G.degree x)
    (a : Room n (t+d)) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) := by
  rw [target_exact l (by omega) (a.mono (by omega))]
  exact (shape_of_cost (A := A) (t := t+d) (by omega) u w).gap l s (by omega) a

theorem clique_exact (l : 180 ≤ n) (s : 128*t ≤ n) (c : G.IsNClique n A)
    (h : G.edgeSet.ncard ≤ n.choose 2+t) (u : ∀ x, 0 < G.degree x)
    (a : Room n t) : diagonalGraphRamsey G = RamseyGaps.diag n :=
  Nat.le_antisymm ((shape_of_clique c.isClique c.card_eq h u).gap l s (by omega) a)
    (clique_range l s c h u).1

#print axioms target_exact
#print axioms erdos_545_gap
#print axioms clique_exact
end Bounds545
