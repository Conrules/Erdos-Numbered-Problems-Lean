import ErdosGraph3.RainbowAPBehrend
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The growth exponent in Erdős 810 is two

An eventual lower bound for the actual edge count,
with no additive loss.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

open Real Filter

lemma power_threshold {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 20 * (n:ℝ) ^ (2-δ) ≤ (n:ℝ)^2 * exp (-4 * √(log n)) := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop ((8/δ)^2), h.eventually_ge_atTop (2*log 20/δ),
    eventually_ge_atTop 1] with n a b k
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from k)
  have u := le_sqrt_of_sq_le a
  have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp u) (sqrt_nonneg (log n))
  have t := sq_sqrt (log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast k))
  have e : log 20 + log n * (2-δ) ≤ log n * 2 + -4 * √(log n) := by
    linarith only [v, (div_le_iff₀ p).mp b, congrArg (fun x => x*δ) t]
  have z := exp_le_exp.mpr e
  rw [exp_add, exp_log (by norm_num : (0:ℝ)<20),exp_add,show log n * 2 =
    log n + log n by ring,exp_add,exp_log hn] at z
  rw [rpow_def_of_pos hn,sq]
  exact z

theorem near_quadratic {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      Rainbow G c ∧ (n:ℝ) ^ (2-ε) ≤ G.edgeSet.ncard := by
  let δ := min ε 1
  filter_upwards [power_threshold (show 0 < δ from lt_min p zero_lt_one),
    eventually_ge_atTop 2] with n a b
  obtain ⟨G,c,t,u⟩ := behrend b
  have k : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have m := one_le_rpow k (show 0 ≤ 2-δ by have := min_le_right ε 1; unfold δ; linarith)
  exact ⟨G,c,t,(rpow_le_rpow_of_exponent_le k (sub_le_sub_left (min_le_left ε 1) 2)).trans
    (by linarith only [a,u,m])⟩

#print axioms power_threshold
#print axioms near_quadratic
end Bounds810.AP
