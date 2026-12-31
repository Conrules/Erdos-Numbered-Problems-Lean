import ErdosGraph3.GapBlockWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The scale k divided by log k

For every fixed block length d, the base in the explicit
bound dominates every power of k with exponent below one.
-/

noncomputable section
namespace RamseyGaps.Blocks
open Finset Filter Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {k l m n s t d : ℕ} {x y : ℝ}

lemma log_small (r : 0 < x) (p : 0 < y) :
    ∀ᶠ k : ℕ in atTop, y * log k ≤ (k:ℝ)^x := by
  have l := (isLittleO_log_rpow_atTop r).bound (inv_pos.mpr p)
  filter_upwards [eventually_ge_atTop (1:ℕ),tendsto_natCast_atTop_atTop.eventually l]
    with k i h
  have q : 1 ≤ (k:ℝ) := by exact_mod_cast i
  change ‖log (k:ℝ)‖ ≤ y⁻¹ * ‖(k:ℝ)^x‖ at h
  rw [Real.norm_of_nonneg (log_nonneg q),Real.norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ p] at h
  exact h

theorem base_grows (d : ℕ) (r : x < 1) (p : 0 < y) :
    ∀ᶠ k : ℕ in atTop, y * (k:ℝ)^x ≤ base d k := by
  filter_upwards [eventually_ge_atTop (4:ℕ),log_small (sub_pos.mpr r)
    (show 0 < 10*y*(d+2:ℝ) by positivity)] with k i h
  have q : 4 ≤ (k:ℝ) := by exact_mod_cast i
  have u : 0 < (k:ℝ) := by linarith
  have v : 0 < log k := log_pos (by linarith)
  have t := mul_le_mul_of_nonneg_right h (rpow_pos_of_pos u x).le
  rw [←rpow_add u,sub_add_cancel,rpow_one] at t
  rw [base,le_div_iff₀ (by positivity)]
  linarith only [q,t]
#print axioms log_small
#print axioms base_grows
end RamseyGaps.Blocks
