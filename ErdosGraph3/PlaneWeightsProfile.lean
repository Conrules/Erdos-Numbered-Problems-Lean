import ErdosGraph3.PlaneWeightsSeed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential decay on both sides of the cap

After removing the exponential tilt, the seed has ratio
at most 3/4 in each direction away from H. Both tails
can therefore be bounded by geometric series.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

def profile (H s : ℕ) := exp ((H:ℝ)-s)*seed H s

lemma profile_nn (H s : ℕ) : 0 ≤ profile H s :=
  mul_nonneg (exp_pos _).le (seed_nn _ _)

lemma left_profile (s m : ℕ) : profile (s+m) s ≤ (3/4:ℝ)^m := by
  refine (mul_le_mul_of_nonneg_left (seed_le_four (s+m) s) (exp_pos _).le).trans ?_
  rw [Nat.cast_add,add_sub_cancel_left,pow_add,
    show (4:ℝ)^s/(4^s*4^m) = 1/4^m by field_simp, ←mul_div_assoc,mul_one,
    show exp (m:ℝ) = exp 1^m by rw [←exp_nat_mul,mul_one],← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_three]) _

lemma right_profile (H m : ℕ) : profile H (H+m) ≤ (3/4:ℝ)^m := by
  refine (mul_le_mul_of_nonneg_left (seed_le_two H (H+m)) (exp_pos _).le).trans ?_
  rw [Nat.cast_add,show (H:ℝ)-(H+m) = -(m:ℝ) by ring,pow_add,
    mul_div_cancel_left₀ _ (by positivity),exp_neg,
    show exp (m:ℝ) = exp 1^m by rw [←exp_nat_mul,mul_one],
    inv_mul_eq_div,← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith [exp_one_gt_d9])

lemma geometric (m : ℕ) : ∑ s ∈ range m, (3/4:ℝ)^s ≤ 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ,pow_zero,←sum_mul]
    linarith
#print axioms left_profile
#print axioms right_profile
#print axioms geometric
end Bounds1159.Greedy
