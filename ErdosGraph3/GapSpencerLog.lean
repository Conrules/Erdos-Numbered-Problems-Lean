import ErdosGraph3.GapLocalBound
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic loss in the local-lemma bound

The first term of the positive series for atanh gives a
rational estimate on log(t−x)−log t. For x at least four
this absorbs the two missing powers at no extra cost.
-/

noncomputable section
namespace RamseyGaps.Spencer
open Finset Filter Real
open scoped Classical

variable {k l m n N : ℕ} {x t y u a b : ℝ}

lemma discount (p : 4 ≤ x) (q : x < t) :
    (t-2) * log (t-x) ≤ (t-2) * log t - x := by
  have a : 0 < x := by linarith
  have b : 0 < t := by linarith
  have d : 0 < 2*t-x := by linarith
  have l : x/(2*t-x) < 1 := (div_lt_one d).mpr (by linarith)
  have i := sum_range_le_log_div (div_nonneg a.le d.le) l 1
  have e : (1+x/(2*t-x))/(1-x/(2*t-x)) = t/(t-x) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    field_simp
    ring
  rw [e,log_div b.ne' (sub_pos.mpr q).ne'] at i
  norm_num at i
  have h : x ≤ (2*(t-2))*(x/(2*t-x)) := by
    rw [←mul_div_assoc,le_div_iff₀ d]
    nlinarith
  linarith only [h,mul_le_mul_of_nonneg_left i (show 0 ≤ t-2 by linarith)]

def correction (t : ℝ) := 3/2 * log t + 3 - log 2 - log (2*π)/2

def scale (t : ℝ) := √2 / exp 1 * 2^(t/2)

lemma scale_pos (t : ℝ) : 0 < scale t := by unfold scale;positivity

lemma log_scale (t : ℝ) : log (scale t) = (t+1)/2 * log 2 - 1 := by
  rw [scale,log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_sqrt (by norm_num),log_exp,log_rpow (by norm_num)]
  ring
#print axioms discount
#print axioms log_scale
end RamseyGaps.Spencer
