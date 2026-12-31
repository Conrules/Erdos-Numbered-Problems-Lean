import ErdosGraph3.HyperRamseyLog

/-!
# Keeping the exponential correction in Stirling's formula

The linear bound on the coefficient can be replaced by a strictly
positive exponential expression. This is useful when the uniformity
and target size grow together.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

def factor (t : ℕ) (b : ℝ) := (t:ℝ) * exp ((term t b-t)/t)

lemma factor_pos (pt : 0 < t) (b : ℝ) : 0 < factor t b := by
  unfold factor
  positivity

lemma factor_least (pt : 0 < t) (b : ℝ) : term t b ≤ factor t b := by
  have p : (0:ℝ) < t := by exact_mod_cast pt
  have w := mul_le_mul_of_nonneg_left (add_one_le_exp ((term t b-t)/t)) p.le
  rw [mul_add,mul_div_cancel₀ _ p.ne'] at w
  unfold factor
  linarith only [w]

theorem full_shift (pt : 0 < t) (h : t ≤ n) (pa : 0 < a)
    (g : exp (t*u) < exp 1*a*(n.choose t:ℝ)) :
    ((t:ℝ)-1)/2 + exp (u-1)*factor t a < n := by
  have p : (0:ℝ) < t := by exact_mod_cast pt
  have x := log_expense pt h pa g
  rw [add_comm,←lt_sub_iff_add_lt]
  apply (log_lt_log_iff (mul_pos (exp_pos _) (factor_pos pt _)) (mid_pos h)).mp
  rw [log_mul (exp_pos _).ne' (factor_pos pt _).ne',log_exp,factor,log_mul p.ne'
    (exp_pos _).ne',log_exp]
  apply lt_of_mul_lt_mul_left _ p.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ p.ne']
  linarith only [x]

#print axioms factor_least
#print axioms full_shift
end Bounds562
