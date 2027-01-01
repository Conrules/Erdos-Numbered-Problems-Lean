import ErdosGraph3.ChromaRamseyEdges
import ErdosGraph3.ChromaRamseyClique

/-!
# Erdős 87. Three sufficient conditions

A bounded clique deficit, bounded excess in the order
or only linearly many extra edges above the clique all
give a fixed positive proportion. A small critical core
suffices even if the ambient graph is arbitrarily large.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V]

def Short (G : SimpleGraph V) (k d : ℕ) :=
  k ≤ G.cliqueNum + d ∨ Fintype.card V ≤ k+d ∨
  2 * #G.edgeFinset ≤ (k+d)*(k-1) ∨
  ∃ S : Finset V, ¬ Bounds627.Paint G S (k-1) ∧ #S ≤ k+d

lemma Short.gap (g : Short G k d) (p : 2 ≤ k) (h : G.chromaticNumber = (k : ℕ∞)) :
    k ≤ G.cliqueNum + d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨S,e⟩ := critical h
  have w := deficit e.1
  rcases g with l|l|l|⟨T,a,b⟩
  · exact l
  · have := card_le_univ S
    omega
  · rw [Nat.succ_sub_one] at l
    have := e.sparse (by omega) l
    omega
  rw [Nat.succ_sub_one] at a
  have := deficit a
  omega

theorem finite_short (g : Short G k d) (p : 2 ≤ k) (h : G.chromaticNumber = (k : ℕ∞)) :
    (23/576:ℝ)^d * diag k ≤ (diagonalGraphRamsey G:ℝ) :=
  price (nonempty_clique h (by omega)) (g.gap p h)

theorem erdos_87_bounded (d : ℕ) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) → Short G k d →
      (diagonalGraphRamsey G:ℝ) > c * diag k := by
  refine ⟨(23/576)^d / 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with k p V _ G h g
  have t : 0 < (diag k:ℝ) :=
    Nat.cast_pos.mpr ((show 0 < k by omega).trans_le (Spencer.trivial_size (by omega)))
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self (by positivity)) t)
    (finite_short g p h)

#print axioms Short.gap
#print axioms finite_short
#print axioms erdos_87_bounded
end Bounds87
