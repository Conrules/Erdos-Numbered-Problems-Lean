import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of choosing ordered positions

An elementary binomial estimate converts a bound on the
number of strings into a union bound over the chosen positions.
-/

noncomputable section
namespace Bounds667.Flags
open Finset Real
open scoped Classical

variable {m n M u : ℕ}

lemma factorial_term (m : ℕ) :
    (m:ℝ)^m / (m.factorial:ℝ) ≤ 3^m := by
  have h := pow_div_factorial_le_exp (m:ℝ) (Nat.cast_nonneg (α := ℝ) m) m
  have w : exp 1 ≤ 3 := by linarith only [exp_one_lt_d9]
  exact h.trans (by
    simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (exp_pos _).le w m)

theorem choose_term (n m : ℕ) :
    n.choose m * m^m ≤ (3*n)^m := by
  have a : (n.choose m:ℝ) * (m:ℝ)^m ≤ (3*(n:ℝ))^m := by
    refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)).trans ?_
    rw [mul_pow,div_mul_eq_mul_div,mul_comm,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (factorial_term m) (by positivity)
  exact_mod_cast a

theorem small (s : 0 < m) (a : 3*n*u < m*M) :
    n.choose m * u^m < M^m := by
  apply (Nat.mul_lt_mul_left (show 0 < m^m by positivity)).mp
  calc
    _ = (n.choose m * m^m)*u^m := by ring
    _ ≤ (3*n)^m * u^m := Nat.mul_le_mul_right _ (choose_term n m)
    _ < _ := by
      rw [← mul_pow,← mul_pow]
      exact Nat.pow_lt_pow_left a s.ne'

#print axioms factorial_term
#print axioms choose_term
#print axioms small
end Bounds667.Flags
