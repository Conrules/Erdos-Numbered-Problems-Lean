import ErdosGraph3.HyperRamseyCentered

/-!
# Linearising the finite lower bound

If exp(tu) is beaten by e times the number of variables in one
constraint times the degree of a variable, Stirling gives a shifted
exponential lower bound on the ambient size.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

def term (t : ℕ) (a : ℝ) := (t:ℝ) + log t/2 + log (2*π)/2 - 1 - log a

lemma log_expense (pt : 0 < t) (h : t ≤ n) (pa : 0 < a)
    (g : exp (t*u) < exp 1*a*(n.choose t:ℝ)) :
    (t:ℝ)*(log t+u-1) + (term t a - t) <
      t * log ((n:ℝ)-((t:ℝ)-1)/2) := by
  have l := mul_lt_mul_of_pos_left g
    (show 0 < (t.factorial:ℝ) from by positivity)
  have b : (t.factorial:ℝ)*exp (t*u) <
      exp 1*a*((n:ℝ)-((t:ℝ)-1)/2)^t := by
    refine l.trans_le ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (centered h) (by positivity)
  have d := mid_pos h
  have e := log_lt_log (by positivity) b
  rw [log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) pa.ne',log_exp] at e
  unfold term
  linarith only [e,Stirling.le_log_factorial_stirling pt.ne']

lemma log_linear (pt : 0 < t) (px : 0 < x)
    (g : (t:ℝ)*(log t+u-1)+y < t*log x) : exp (u-1)*(t+y) < x := by
  have p : (0:ℝ) < t := by positivity
  have h := log_le_sub_one_of_pos (div_pos px (mul_pos (exp_pos (u-1)) p))
  rw [log_div px.ne' (by positivity),log_mul (by positivity) p.ne',log_exp] at h
  have e : y + t < t * (x / (exp (u-1)*t)) := by
    linarith only [g,mul_le_mul_of_nonneg_left h p.le]
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity)] at e
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [e]

theorem shifted (pt : 0 < t) (h : t ≤ n) (pa : 0 < a)
    (g : exp (t*u) < exp 1*a*(n.choose t:ℝ)) :
    ((t:ℝ)-1)/2 + exp (u-1)*term t a < n := by
  have i := log_linear pt (mid_pos h) (log_expense pt h pa g)
  rw [add_sub_cancel] at i
  linarith only [i]

#print axioms log_expense
#print axioms log_linear
#print axioms shifted
end Bounds562
