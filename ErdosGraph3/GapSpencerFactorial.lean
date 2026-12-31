import ErdosGraph3.GapSpencerLog
import Mathlib.Data.Nat.Choose.Cast

/-!
# Using Stirling with two fewer variables

Express (k−2)! through k!, then keep the half logarithm
in Stirling's bound. This yields a loss of 3/2 log k plus
an explicit constant in the factor multiplying 2^(k/2).
-/

noncomputable section
namespace RamseyGaps.Spencer
open Finset Filter Real
open scoped Classical

variable {k l m n N : ℕ} {x t y u a b : ℝ}

lemma shift_factorial (p : 3 ≤ k) :
    (k:ℝ)*log k-k+log k/2+log (2*π)/2-2*log k ≤ log ((k-2).factorial:ℝ) := by
  have pk : 0 < k := by omega
  have h := Stirling.le_log_factorial_stirling (show k ≠ 0 by omega)
  have u : 0 < (k:ℝ)-1 := by
    have : (3:ℝ) ≤ k := by exact_mod_cast p
    linarith
  have e : (k.factorial:ℝ) = k*((k:ℝ)-1)*(↑(k-2).factorial:ℝ) := by
    have m := Nat.factorial_succ (k-2)
    have n := Nat.factorial_succ (k-1)
    rw [show k-2+1 = k-1 by omega] at m
    rw [show k-1+1 = k by omega,m,← mul_assoc] at n
    rw [n,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  rw [e,log_mul (x := (k:ℝ)*(k-1)) (by positivity) (by positivity),log_mul (by positivity) u.ne'] at h
  linarith only [h,log_le_log u (show (k:ℝ)-1 ≤ k by linarith)]

lemma cost (p : 3 ≤ k) (l : 4 ≤ x) (r : x < k)
    (c : correction k ≤ x) :
    1 + 2*log k + ((k:ℝ)-2) * log (scale k * (k-x))
      - log ((k-2).factorial:ℝ) ≤ (k.choose 2:ℝ) * log 2 := by
  rw [log_mul (scale_pos _).ne' (sub_pos.mpr r).ne',log_scale,Nat.cast_choose_two]
  unfold correction at c
  linarith only [discount l r,shift_factorial p,c]
#print axioms shift_factorial
#print axioms cost
end RamseyGaps.Spencer
