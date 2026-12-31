import ErdosGraph3.HyperRamseyVary

/-!
# The singly exponential lower scale for triples

On the scale k times 2^(k²/6), every constant below 2^(1/3)/e
is eventually attainable. In particular, log R₃ has a quadratic
lower bound with its exact random-colouring coefficient.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

lemma exponent_compare (h : 4 ≤ k) :
    ((k:ℝ)^2+2)/6 ≤ (k.choose 3:ℝ)/(k-3:ℕ) := by
  have u : 0 < k-3 := by omega
  rw [le_div_iff₀ (by positivity),triple_count (by omega),
    Nat.cast_sub (by omega),Nat.cast_ofNat]
  linarith

theorem triple_scale (h : a < (2:ℝ)^(1/3:ℝ) / exp 1) :
    ∀ᶠ k : ℕ in atTop, a*((k:ℝ)*2^((k:ℝ)^2/6)) < R 3 k := by
  let b := (2:ℝ)^(1/3:ℝ)
  have bp : 0 < b := by unfold b; positivity
  have w : a/b < 1/exp 1 := (div_lt_iff₀ bp).mpr (by
    rw [one_div,inv_mul_eq_div]
    exact h)
  filter_upwards [fixed (by decide : 0 < 3) w,eventually_ge_atTop (4:ℕ)] with k i j
  have p : 0 < k := by omega
  have v : 0 < (R 3 k:ℝ) := by exact_mod_cast p.trans_le (size_le 3 k)
  by_cases z : 0 ≤ a
  · rw [normalized,lt_div_iff₀ (by positivity)] at i
    have u := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (exponent_compare j)
    refine lt_of_le_of_lt ?_ i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u
      (Nat.cast_nonneg k)) (div_nonneg z bp.le))
    rw [show ((k:ℝ)^2+2)/6 = (1:ℝ)/3+k^2/6 by ring,rpow_add (by norm_num : (0:ℝ) < 2)]
    unfold b
    apply le_of_eq
    field_simp
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge z) (by positivity)) v

theorem log_triples : ∀ᶠ k : ℕ in atTop,
    log 2/6 * (k:ℝ)^2 + log k - 1 < log (R 3 k) := by
  have e := one_lt_rpow (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 1/3)
  filter_upwards [triple_scale (div_lt_div_of_pos_right e (exp_pos 1)),
    eventually_gt_atTop (0:ℕ)] with k i j
  have g := log_lt_log (by positivity) i
  rw [log_mul (by positivity) (by positivity),log_div (by norm_num) (by positivity),
    log_one,log_exp,log_mul (by positivity) (by positivity),log_rpow (by norm_num)] at g
  linarith only [g]

#print axioms triple_scale
#print axioms log_triples
end Bounds562
