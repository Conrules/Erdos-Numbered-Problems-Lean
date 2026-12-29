import ErdosGraph3.SixPrimeGrowth

/-!
# Explicit control of prime powers and logarithms

Use the three-term prime power bound from Mathlib to
keep the error proportional to the square root. A separate
logarithm comparison supplies a positive main term.
-/

noncomputable section
namespace Bounds766.Interval
open Finset Real Chebyshev Filter
open ArithmeticFunction hiding log id
open scoped Classical

variable {m n d N : ℕ}

lemma log_four : log 4 = 2*log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  norm_num

lemma log_two : (1:ℝ)/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  linarith [log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

lemma power_term {x a : ℝ} (u : 1 ≤ x) (v : 2 ≤ a) :
    ψ (x ^ a⁻¹) ≤ 6*√x := by
  have t : x ^ a⁻¹ ≤ √x := by
    rw [sqrt_eq_rpow,← one_div a]
    exact Real.rpow_le_rpow_of_exponent_le u (one_div_le_one_div_of_le
      (by norm_num) v)
  have p : 0 ≤ x ^ a⁻¹ := by positivity
  have q := psi_le_const_mul_self p
  rw [log_four] at q
  linarith only [q,t,mul_le_mul_of_nonneg_right log_two.2 p]

lemma power_error {x : ℝ} (h : 1 ≤ x) : ψ x - θ x ≤ 18*√x := by
  have a := power_term h (show (2:ℝ) ≤ 2 by norm_num)
  have b := power_term h (show (2:ℝ) ≤ 3 by norm_num)
  have c := power_term h (show (2:ℝ) ≤ 5 by norm_num)
  linarith only [a,b,c,psi_sub_theta_le_psi_add_psi_add_psi x]

lemma slope_eq : slope = 14*log 2 + 9*log 3 + 5*log 5 := by
  have l (a b : ℝ) (u : 0 < a) (v : 0 < b) : log (a*b) = log a + log b :=
    Real.log_mul u.ne' v.ne'
  unfold slope
  rw [show (30:ℝ) = 2*15 by norm_num,l 2 15 (by norm_num) (by norm_num),
    show (15:ℝ) = 3*5 by norm_num,l 3 5 (by norm_num) (by norm_num),
    show (10:ℝ) = 2*5 by norm_num,l 2 5 (by norm_num) (by norm_num),
    show (6:ℝ) = 2*3 by norm_num,l 2 3 (by norm_num) (by norm_num)]
  ring

lemma slope_gap : 7/2 ≤ slope - 15*log 4 := by
  have p := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  have q := Real.log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ) ≤ 5)
  rw [log_pow,log_pow] at p
  norm_num only [Nat.cast_ofNat] at p
  rw [log_four] at q
  rw [slope_eq,log_four]
  linarith only [log_two.1,p,q]

lemma small_log {x : ℝ} (p : 0 < x) : 1 + log x ≤ 2*√x := by
  have a := log_le_sub_one_of_pos (Real.sqrt_pos.mpr p)
  rw [Real.log_sqrt p.le] at a
  linarith only [a]

#print axioms power_error
#print axioms slope_gap
#print axioms small_log
end Bounds766.Interval
