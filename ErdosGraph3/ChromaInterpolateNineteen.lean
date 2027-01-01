import ErdosGraph3.ChromaInterpolateLog

/-!
# One nineteenth of the gap to the diagonal Ramsey number

Combining the two core estimates gives R(G)^19 >
R(K,K) L(K)^18, with K = k+1 and L(K) = c K 2^(K/2).
Both the estimate and the order threshold improve the
earlier asymptotic uses of the exponent 1/29.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

theorem nineteen (u : 0 < c) (g : c < √2 / exp 1) :
    ∀ᶠ k : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V),
      G.chromaticNumber = ((k+1:ℕ):ℕ∞) → Critical G S k → 9*#S ≤ 14*k →
      (diag (k+1):ℝ)*(line c (k+1))^18 < (diagonalGraphRamsey G:ℝ)^19 := by
  obtain ⟨N,q⟩ := eventually_atTop.1 (short_gain u g)
  obtain ⟨M,r⟩ := eventually_atTop.1 (center_bound g)
  have b : ∀ᶠ k : ℕ in atTop, 1/c ≤ (k:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,b] with k z v i V _ G S w h y
  have l : k+1 ≤ #S := h.long
  have e : 0 < (line c (k+1)) := by unfold line;positivity
  have f : 0 < (diagonalGraphRamsey G:ℝ) :=
    Nat.cast_pos.mpr ((Nat.zero_lt_of_lt h.long).trans_le ((card_le_univ S).trans (order G)))
  have a : 0 < (diag (k+1):ℝ) := Nat.cast_pos.mpr (positive k k)
  rcases le_or_gt (16*#S) (21*k) with j|j
  · obtain ⟨t,t'⟩ := Nat.exists_eq_add_of_le l
    have d := deficit h.1
    have m := log_clique (nonempty_clique w (by omega : 0 < k+1))
      (by omega : 0 < k+1) (by omega : k+1 ≤ G.cliqueNum+t)
    have s := q (#S) (by omega) V G S k t h rfl t' j
    apply combine e f a (log_line u (by omega : 0 < k+1) l s)
    refine Or.inl ?_
    linarith only [m,mul_le_mul_of_nonneg_left log_fee (Nat.cast_nonneg (α := ℝ) t)]
  have t := r (#S) (by omega) V G S k h rfl j.le y
  apply combine e f a (log_line u (by omega : 0 < k+1) l t)
  refine Or.inr ?_
  have l' : 1 ≤ c*((k+1:ℕ):ℝ) := by
    rw [div_le_iff₀ u] at i
    push_cast
    linarith only [i,u]
  linarith only [excess l']

#print axioms nineteen
end Bounds87.Dense
