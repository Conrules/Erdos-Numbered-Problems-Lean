import ErdosGraph3.ShortCriticalClique
import ErdosGraph3.ThreeEdgesObstruction

/-!
# Applying the chromatic criterion to Erdős 545

For the original edge count and n ≥ 6, chromatic
number at least n ensures a clique of size n. For
n ≥ 192 and t ≤ 3 we thus recover the comparison up
to the sole possible triangle exception using only a
chromatic assumption.
-/

noncomputable section
namespace Bounds87.Short
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T U D A B : Finset V}
  {x y z : V} {k n t r s a b d : ℕ}

open Bounds545
variable [Fintype V]

theorem main_clique (p : 6 ≤ n) (h : (n : ℕ∞) ≤ G.chromaticNumber)
    (l : t < n) (w : G.edgeSet.ncard ≤ n.choose 2+t) : ∃ A, G.IsNClique n A := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one] at w ⊢
  exact clique (by omega) h (by omega)

variable [DecidableRel G.Adj]

theorem erdos_545_chromatic (p : 192 ≤ n) (h : (n : ℕ∞) ≤ G.chromaticNumber)
    (l : t ≤ 3) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) + 1 := by
  obtain ⟨_,c⟩ := main_clique (by omega) h (by omega : t < n) b.le
  exact Three.erdos_545_three_add_one p c l u b

theorem erdos_545_reduction (p : 192 ≤ n) (h : (n : ℕ∞) ≤ G.chromaticNumber)
    (l : t ≤ 3) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t)
    (z : diagonalGraphRamsey (knPlusTEdges n t) < diagonalGraphRamsey G) :
    t = 3 ∧ (∃ A, G.IsNClique n A ∧ Three.Triangle G A) ∧
    RamseyGaps.diag n = R n (n-1) + (2*n-2) ∧
    diagonalGraphRamsey (knPlusTEdges n t) = RamseyGaps.diag n ∧
    diagonalGraphRamsey G = RamseyGaps.diag n + 1 := by
  obtain ⟨A,c⟩ := main_clique (by omega) h (by omega : t < n) b.le
  obtain ⟨a,i,j⟩ := Three.obstruction p c l u b z
  exact ⟨a,⟨A,c,i⟩,j⟩

#print axioms main_clique
#print axioms erdos_545_chromatic
#print axioms erdos_545_reduction
end Bounds87.Short
