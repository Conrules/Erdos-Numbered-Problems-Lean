import ErdosGraph3.ThreeEdgesReduce

/-!
# The only possible failure with a clique and three extra edges

Here G has no isolates and m = binom(n,2)+t edges.
For t ≤ 3 and n ≥ 192, a counterexample containing
a clique of order n must be the triangle extension.
Even then both numerical equalities on the classical
and generalized Ramsey numbers would have to hold.
-/

noncomputable section
namespace Bounds545.Three
open Finset SimpleGraph Bounds87 Bounds545.Forest Bounds545.Sparse RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable [Fintype V] [DecidableRel G.Adj]

theorem obstruction (p : 192 ≤ n) (c : G.IsNClique n A) (l : t ≤ 3)
    (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t)
    (z : diagonalGraphRamsey (knPlusTEdges n t) < diagonalGraphRamsey G) :
    t = 3 ∧ Triangle G A ∧
    RamseyGaps.diag n = R n (n-1) + (2*n-2) ∧
    diagonalGraphRamsey (knPlusTEdges n t) = RamseyGaps.diag n ∧
    diagonalGraphRamsey G = RamseyGaps.diag n + 1 := by
  have e : edges G A = n.choose 2 := inside_clique c.isClique c.card_eq
  obtain ⟨a,h⟩ := reduce p c.card_eq l u (by rw [e];exact b.le) z
  refine ⟨a,h,?_⟩
  obtain ⟨x,y,r,g⟩ := h
  have k := target_lower n t
  rcases Ear.triangle (g.model (by rw [c.card_eq];omega) (by simp)) c
      (by omega) (union_compl A) with j|⟨j,f⟩
  · omega
  exact ⟨f,by omega,j⟩

theorem erdos_545_three (p : 192 ≤ n) (c : G.IsNClique n A) (l : t ≤ 3)
    (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t)
    (h : ¬ Triangle G A ∨ R n (n-1) + (2*n-2) < RamseyGaps.diag n ∨
      RamseyGaps.diag n < diagonalGraphRamsey (knPlusTEdges n t)) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) := by
  by_contra! z
  obtain ⟨_,i,j,k,_⟩ := obstruction p c l u b z
  rcases h with h|h|h
  · exact h i
  · omega
  omega

theorem erdos_545_three_add_one (p : 192 ≤ n) (c : G.IsNClique n A) (l : t ≤ 3)
    (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) + 1 :=
  three p c.card_eq l u (by
    have e : edges G A = n.choose 2 := inside_clique c.isClique c.card_eq
    rw [e];exact b.le)

#print axioms obstruction
#print axioms erdos_545_three
#print axioms erdos_545_three_add_one
end Bounds545.Three
