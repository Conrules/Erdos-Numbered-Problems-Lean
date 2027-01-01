import ErdosGraph3.ChromaInterpolateEdge

/-!
# The squared logarithmic allowance

In the earlier two-constant result for Erdős 87 an edge
allowance within 666 log²(2K) of (K−1)² is enough. The
converse uses 820 in place of 666.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

variable [Fintype V]

lemma edge_range (p : 6 ≤ j) (h : (j:ℕ∞) ≤ G.chromaticNumber) (v : 0 ≤ a)
    (w : (#G.edgeFinset:ℝ) + (4*(a+6)*(4*(a+6)+1)/2)*(log (2*j))^2 ≤ ((j:ℝ)-1)^2) :
    eligible G j a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨S,t⟩ := Short.from_chromatic h
  refine Or.inr (Or.inr ⟨S,by simpa using t.1,?_⟩)
  let L := log (2*(k.succ:ℝ))
  have i : 1 ≤ L :=
    (log_one p).trans (log_le_log (Nat.cast_pos.mpr (Nat.succ_pos k))
      (by linarith only [Nat.cast_nonneg (α := ℝ) k.succ]))
  have r : 0 < L := by linarith
  have z : L ≤ L^2 := by nlinarith only [i]
  have g := mul_le_mul_of_nonneg_left z (show 0 ≤ 4*(a+6) by positivity)
  have m : (k.succ:ℝ)-1 = k := by simp
  rw [cutoff,m]
  rw [m] at w
  apply save t (show 0 < 4*(a+6)*L by positivity)
  unfold L at g ⊢
  linarith only [w,g]

theorem erdos_87_near_square (u : 0 < c) (g : c < √2 / exp 1) :
    ∀ᶠ K : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (K:ℕ∞) ≤ G.chromaticNumber →
      (#G.edgeFinset:ℝ) + 666*(log (2*K))^2 ≤ ((K:ℝ)-1)^2 →
      c*K*2^((K:ℝ)/2) < diagonalGraphRamsey G ∧
      (G.cliqueNum < K → 2*c*K*2^((K:ℝ)/2) < diagonalGraphRamsey G) := by
  filter_upwards [twice u g,eventually_ge_atTop 6] with K f r V _ G h w
  exact f V G h (edge_range r h (by norm_num) (by norm_num;exact w))

theorem bounded_gap_square (a : ℝ) :
    ∃ d : ℕ, ∀ᶠ K : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (K:ℕ∞) ≤ G.chromaticNumber →
      (#G.edgeFinset:ℝ) + 820*(log (2*K))^2 ≤ ((K:ℝ)-1)^2 →
      (diagonalGraphRamsey G:ℝ) ≤ a*K*2^((K:ℝ)/2) → K ≤ G.cliqueNum+d := by
  obtain ⟨d,l⟩ := bounded_gap a
  refine ⟨d,?_⟩
  filter_upwards [l,eventually_ge_atTop 6] with K f r V _ G h w
  exact f V G h (edge_range r h (by norm_num) (by norm_num;exact w))

#print axioms edge_range
#print axioms erdos_87_near_square
#print axioms bounded_gap_square
end Bounds87.Dense
