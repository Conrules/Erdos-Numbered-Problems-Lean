import ErdosGraph3.ChromaLocalFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spencer's leading constant with missing edges

There is a uniform allowance of order n/log n for each
strictly smaller positive leading constant. In particular
o(n/log n) missing edges preserve every such lower bound.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

lemma log_one (p : 6 ≤ n) : 1 ≤ log n := by
  have h : 6 ≤ (n:ℝ) := by exact_mod_cast p
  exact (le_log_iff_exp_le (by linarith)).mpr (by linarith only [h,exp_one_lt_three])

lemma correction_bound (p : 6 ≤ n) : correction n ≤ 5 * log n := by
  unfold correction
  linarith only [log_one p,log_nonneg (by norm_num : (1:ℝ) ≤ 2),
    log_nonneg (show 1 ≤ 2*π by linarith only [pi_gt_three])]

lemma log_small (p : 0 < a) : ∀ᶠ n : ℕ in atTop, log n ≤ a*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (isLittleO_log_id_atTop.bound p),
    eventually_ge_atTop 6] with n h m
  simpa only [id,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (zero_le_one.trans (log_one m))] using h

lemma margin (g : c < √2 / exp 1) :
    ∃ ε > (0:ℝ), c ≤ √2 / exp 1 * (1 - 5*ε) := by
  have q : 0 < √2 / exp 1 := by positivity
  refine ⟨(√2 / exp 1 - c) / (5*(√2 / exp 1)),by exact div_pos (sub_pos.mpr g) (by positivity),?_⟩
  apply le_of_eq
  field_simp
  ring

theorem almost_complete (g : c < √2 / exp 1) :
    ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
      Fintype.card V = n → n.choose 2 ≤ #G.edgeFinset + d → (d:ℝ)*log n ≤ ε*n →
      c*n*2^((n:ℝ)/2) < diagonalGraphRamsey G := by
  obtain ⟨ε,l,h⟩ := margin g
  refine ⟨ε,l,?_⟩
  filter_upwards [eventually_ge_atTop 6,log_small (show 0 < ε/5 by positivity)]
    with n p r V _ G d e u v
  have w : (1 - 5*ε)*(n:ℝ) ≤ n-correction n-4*d*log n := by
    linarith only [r,v,correction_bound p]
  have s : c*n ≤ √2 / exp 1*(n-correction n-4*d*log n) := by
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ √2 / exp 1)]
  refine lt_of_le_of_lt ?_ (linear e u p)
  unfold scale
  linarith only [mul_le_mul_of_nonneg_right s
    (by positivity : 0 ≤ (2:ℝ)^((n:ℝ)/2))]

#print axioms log_one
#print axioms correction_bound
#print axioms log_small
#print axioms margin
#print axioms almost_complete
end Bounds87.Dense
