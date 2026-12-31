import ErdosGraph3.GapSpencerFinite
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The secondary term from k = 6 onwards

For k at least six the logarithmic correction exceeds
four. Keep the exact constant 3 − log 2 − log(2π)/2
from the Stirling calculation.
-/

noncomputable section
namespace RamseyGaps.Spencer
open Finset Filter Real
open scoped Classical

variable {k l m n N : ℕ} {x t y u a b : ℝ}

lemma correction_ge (h : 6 ≤ t) : 4 ≤ correction t := by
  have p : 0 < t := by linarith
  have c : exp 1 ^ 2 * 2^2 * (2*π) ≤ t^3 := by
    calc
      _ ≤ (11/4:ℝ)^2 * 2^2 * (2*3.15) := by
        gcongr
        · linarith only [exp_one_lt_d9]
        · exact pi_lt_d2.le
      _ ≤ (6:ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  have l := log_le_log (by positivity) c
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_pow,log_pow] at l
  norm_num at l
  unfold correction
  linarith only [l]

theorem second_term (h : 6 ≤ k) :
    2 + √2 / exp 1 * 2^((k:ℝ)/2) *
      (k - (3/2 * log k + 3 - log 2 - log (2*π)/2)) < (diag k:ℝ) :=
  finite_bound (by omega : 3 ≤ k) (correction_ge (by exact_mod_cast h)) le_rfl
#print axioms correction_ge
#print axioms second_term
end RamseyGaps.Spencer
