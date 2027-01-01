import ErdosGraph3.ChromaLocalShift

/-!
# Two leading constants below twice the chromatic number

For every fixed c < √2/e and all large K, the applicable
range extends through order 2(K−1) − 36 log(2K).
In the absence of a K-clique the constant doubles.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

theorem twice (u : 0 < c) (g : c < √2 / exp 1) :
    ∀ᶠ K : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (K:ℕ∞) ≤ G.chromaticNumber → eligible G K 3 →
      c*K*2^((K:ℝ)/2) < diagonalGraphRamsey G ∧
      (G.cliqueNum < K → 2*c*K*2^((K:ℝ)/2) < diagonalGraphRamsey G) := by
  filter_upwards [shift u g (le_refl (0:ℝ))] with K q V _ G h w
  rw [zero_add] at q
  have s := q V G h w
  constructor
  · simpa using s 0 (by simp) (Or.inl rfl)
  intro i
  have a := s 2 (by norm_num) (Or.inr ⟨i,by omega⟩)
  rw [Nat.cast_ofNat,show ((K:ℝ)+2)/2 = K/2+1 by ring,
    rpow_add (by norm_num : (0:ℝ) < 2),rpow_one] at a
  linarith only [a]

theorem erdos_87_alternative (u : 0 < c) (g : c < √2 / exp 1) :
    ∀ᶠ K : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (K:ℕ∞) ≤ G.chromaticNumber →
      ((Fintype.card V:ℝ)+36*log (2*K) ≤ 2*((K:ℝ)-1) ∨
       (#G.edgeFinset:ℝ) ≤ ((K:ℝ)-1)*(K-1-18*log (2*K))) →
      diag K ≤ diagonalGraphRamsey G ∨
        2*c*K*2^((K:ℝ)/2) < diagonalGraphRamsey G := by
  filter_upwards [twice u g] with K j V _ G h w
  rcases le_or_gt K G.cliqueNum with r|r
  · exact Or.inl (clique_lower r)
  refine Or.inr ((j V G h ?_).2 r)
  rcases w with w|w
  · exact Or.inl (by unfold cutoff;linarith only [w])
  exact Or.inr (Or.inl (by unfold cutoff;linarith only [w]))

#print axioms twice
#print axioms erdos_87_alternative
end Bounds87.Dense
