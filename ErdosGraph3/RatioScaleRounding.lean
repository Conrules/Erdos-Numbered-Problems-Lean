import ErdosGraph3.RatioScaleSandwich

/-!
# Rounding the square root of the minimum product

The strict inverse B differs from the real square root of p by less
than one. Thus log n/B(n) has the required square-root limit.
-/

noncomputable section
namespace Bounds627.Scale
open Finset Real Filter Bounds627
open scoped Topology
open scoped Classical

variable {k m n i j : ℕ} {a b r s t w x y z ε : ℝ}

open RamseyGaps.Inverse

def rounding (n : ℕ) := (p n:ℝ)/(B n:ℝ)^2

def exponent (n : ℕ) := log n / B n

lemma rounding_one : Tendsto rounding atTop (𝓝 1) := by
  have h := (shift.comp B_grows).pow 2
  rw [one_pow] at h
  refine h.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n i
    change (((B n-1:ℕ):ℝ)/B n)^2 ≤ (p n:ℝ)/(B n:ℝ)^2
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (lower_square i).le) (sq_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n i
  exact div_le_one_of_le₀ (by exact_mod_cast upper_square n) (sq_nonneg _)

lemma exponent_sq (h : 0 < n) : exponent n ^ 2 = prod n * rounding n := by
  have u := B_pos h
  have v := p_pos h
  unfold exponent prod rounding
  field_simp

lemma exponent_nn (n : ℕ) : 0 ≤ exponent n :=
  div_nonneg (log_natCast_nonneg _) (by positivity)

theorem squared (a : 0 ≤ r) :
    Tendsto prod atTop (𝓝 (r^2)) ↔ Tendsto exponent atTop (𝓝 r) := by
  constructor
  · intro t
    have v := (t.mul rounding_one).sqrt
    rw [mul_one,Real.sqrt_sq a] at v
    refine v.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n i
    rw [←exponent_sq i,Real.sqrt_sq (exponent_nn n)]
  intro t
  have v := (t.pow 2).div rounding_one one_ne_zero
  rw [div_one] at v
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n i
  have b := B_pos i
  have c := p_pos i
  have w : 0 < rounding n := by unfold rounding;positivity
  change (exponent n)^2 / rounding n = prod n
  rw [exponent_sq i,mul_div_cancel_right₀ _ w.ne']
#print axioms rounding_one
#print axioms exponent_sq
#print axioms squared
end Bounds627.Scale
