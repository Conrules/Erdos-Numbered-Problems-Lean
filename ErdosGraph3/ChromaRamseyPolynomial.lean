import ErdosGraph3.ChromaRamseyQuadratic
import ErdosGraph3.GapSpencerLimit

/-!
# Erdős 87. A polynomial factor above the uniform first moment

Fix a bound Ck² on the number of edges or Ck on the
order of a set needing at least k colours. The diagonal
Ramsey number of the target exceeds 2^(k/2) times a
positive power of k, with exponent depending only on C.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

lemma scaled_clique :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) < (diag k:ℝ) / level k := by
  have p : (1:ℝ)/4 < √2 / exp 1 := by
    rw [lt_div_iff₀ (exp_pos _)]
    have v : (1:ℝ) ≤ √2 := by
      exact one_le_sqrt.mpr (by norm_num)
    linarith only [v,exp_one_lt_d9]
  filter_upwards [Spencer.lower p,eventually_ge_atTop 1] with k h t
  have i : 0 < k := t
  rw [lt_div_iff₀ (by positivity)] at h
  rw [lt_div_iff₀ (level_pos _),level]
  linarith only [h]

theorem erdos_87_polynomial (b : ℕ) :
    ∃ a > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.chromaticNumber = (k:ℕ∞) → eligible G k b →
      (k:ℝ)^a * 2^((k:ℝ)/2)/4 < diagonalGraphRamsey G := by
  have p := (exponent_range b).1
  refine ⟨exponent b,p,?_⟩
  filter_upwards [scaled_clique,eventually_ge_atTop 2] with k h t V _ G w u
  have a := mul_lt_mul_of_pos_left
    (rpow_lt_rpow (Nat.cast_nonneg k) h p) (level_pos k)
  have l := a.trans_le (erdos_87_interpolation w t u)
  rw [level] at l
  linarith only [l]

#print axioms scaled_clique
#print axioms erdos_87_polynomial
end Bounds87
