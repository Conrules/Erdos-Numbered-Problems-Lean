import ErdosGraph3.GapBlockGrowth

/-!
# Bounded gaps between large increments

For fixed d ≥ 2 and a < (d+2)/2, every sufficiently
late interval of d consecutive indices contains some j
with R(j+1) − R(j) > C j^a. Here C can be arbitrarily large
but is fixed before the starting index is chosen.
-/

noncomputable section
namespace RamseyGaps.Blocks
open Finset Filter Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {k l m n s t d : ℕ} {x y : ℝ}

lemma power_grows (d : ℕ) (r : x < power d) (p : 1 ≤ y) :
    ∀ᶠ k : ℕ in atTop, y * (k:ℝ)^x ≤ base d k ^ power d := by
  have q : 1 ≤ power d := by unfold power;linarith [Nat.cast_nonneg (α := ℝ) d]
  have u : 0 < power d := by linarith
  have v : 0 < y := by linarith
  filter_upwards [base_grows d ((div_lt_one u).mpr r) v] with k h
  refine le_trans ?_ (rpow_le_rpow (by positivity) h u.le)
  rw [mul_rpow v.le (by positivity),←rpow_mul (by positivity),div_mul_cancel₀ _ u.ne']
  have l := rpow_le_rpow_of_exponent_le p q
  rw [rpow_one] at l
  exact mul_le_mul_of_nonneg_right l (by positivity)

lemma nearby (e : 0 ≤ x) (p : d ≤ k) (i : m < k+d) :
    (m:ℝ)^x ≤ 2^x * (k:ℝ)^x := by
  rw [←mul_rpow (by norm_num) (by positivity)]
  exact rpow_le_rpow (by positivity) (by exact_mod_cast show m ≤ 2*k by omega) e

theorem dense_gaps (p : 2 ≤ d) (e : 0 ≤ x) (r : x < power d) (t : 0 < y) :
    ∀ᶠ k : ℕ in atTop, ∃ j, k ≤ j ∧ j < k+d ∧ y * (j:ℝ)^x < jump j := by
  let C := (d:ℝ)*y*2^x + 2
  have q : 1 ≤ C := by
    have : 0 ≤ (d:ℝ)*y*2^x := by positivity
    unfold C
    linarith
  filter_upwards [eventually_ge_atTop d,power_grows d r q,
    base_grows d (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 2)] with k i h l
  rw [rpow_zero,mul_one] at l
  obtain ⟨j,a,b,c⟩ := block (by omega) p l
  have g := nearby e i b
  have z : 1 ≤ (k:ℝ)^x :=
    one_le_rpow (by exact_mod_cast show 1 ≤ k by omega) e
  have f : (0:ℝ) < d := by exact_mod_cast show 0 < d by omega
  have w := mul_le_mul_of_nonneg_left g (mul_pos f t).le
  have u : 0 ≤ (d:ℝ)*y*(2^x*(k:ℝ)^x) := by positivity
  refine ⟨j,a,b,?_⟩
  apply lt_of_mul_lt_mul_left _ f.le
  unfold C at h
  linarith only [w,z,u,h,c]
#print axioms power_grows
#print axioms nearby
#print axioms dense_gaps
end RamseyGaps.Blocks
