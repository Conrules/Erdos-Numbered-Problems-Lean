import ErdosGraph3.HyperRamseyCorrection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# When the logarithmic corrections suffice

The same cutoff k ≥ 10 works for both graphs and triples.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

lemma floor_2 (h : 10 ≤ x) : 2*(2:ℝ) ≤ correction 2 x := by
  have g : exp 1 ^ 2 * 4^2 * (2*π) ≤ x^3 := by
    calc
      _ ≤ (11/4:ℝ)^2 * 4^2 * (2*3.15) := by
        gcongr
        · linarith only [exp_one_lt_d9]
        · exact pi_lt_d2.le
      _ ≤ (10:ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  have l := log_le_log (by positivity) g
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_pow,log_pow] at l
  have a : log (4:ℝ) = log 2 + log 2 := by
    rw [←log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num [correction,Nat.factorial] at l ⊢
  linarith only [l,a]

lemma floor_3 (h : 10 ≤ x) : 2*(3:ℝ) ≤ correction 3 x := by
  have g : exp 1 ^ 4 * 12^2 * (2*π) ≤ x^5 := by
    calc
      _ ≤ (11/4:ℝ)^4 * 12^2 * (2*3.15) := by
        gcongr
        · linarith only [exp_one_lt_d9]
        · exact pi_lt_d2.le
      _ ≤ (10:ℝ)^5 := by norm_num
      _ ≤ _ := by gcongr
  have l := log_le_log (by positivity) g
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_pow,log_pow] at l
  have a : log (12:ℝ) = log 2 + log 6 := by
    rw [←log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num [correction,Nat.factorial] at l ⊢
  linarith only [l,a]

#print axioms floor_2
#print axioms floor_3
end Bounds562
