import ErdosGraph3.HyperRamseyGraph
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Keeping the coefficient in terms of k

Move both occurrences of choose(k,r) to the same side, then use
Stirling only at k. The resulting expression isolates the exact
logarithmic correction and the constant at each fixed uniformity.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

def correction (r : ℕ) (k : ℝ) : ℝ :=
  (r-1/2:ℝ)*log k + r + 1 - log 2 - log (r.factorial:ℝ) - log (2*π)/2

lemma factorial_ratio (p : 0 < k) (h : r ≤ k) :
    (((k-r:ℕ):ℝ))*(log k-1) - correction r k ≤
      log ((k-r).factorial:ℝ) - log (k.choose r) - 1 + log 2 := by
  have b : 0 < k.choose r := Nat.choose_pos h
  have f := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial h)
  rw [Nat.cast_mul,Nat.cast_mul] at f
  have i : (r.factorial:ℝ)*(k.choose r:ℝ) ≤ (k:ℝ)^r := by
    rw [←Nat.cast_mul,←Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.descFactorial_le_pow k r
  have w := log_le_log (by positivity) i
  rw [log_mul (by positivity) (by positivity),log_pow] at w
  have g := Stirling.le_log_factorial_stirling p.ne'
  rw [←f,log_mul (x := (k.choose r:ℝ)*r.factorial) (by positivity) (by positivity),
    log_mul (x := (k.choose r:ℝ)) (by positivity) (by positivity)] at g
  unfold correction
  rw [Nat.cast_sub h]
  linarith only [g,w]

lemma log_centered {b : ℕ} (h : t ≤ n) (b0 : 0 < b)
    (z : (2:ℝ)^b < exp 1*b*(n.choose t:ℝ)) :
    b * log 2 + log (t.factorial:ℝ) - log b - 1 <
      t * log ((n:ℝ)-((t:ℝ)-1)/2) := by
  have g : (2:ℝ)^b * t.factorial <
      exp 1*b*((n:ℝ)-((t:ℝ)-1)/2)^t := by
    refine (mul_lt_mul_of_pos_right z (by positivity : (0:ℝ) < t.factorial)).trans_le ?_
    rw [mul_assoc (exp 1 * b),mul_comm (n.choose t:ℝ)]
    exact mul_le_mul_of_nonneg_left (centered h) (by positivity)
  have d := mid_pos h
  have e := log_lt_log (by positivity) g
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),log_exp] at e
  linarith only [e]

#print axioms factorial_ratio
#print axioms log_centered
end Bounds562
