import ErdosGraph3.BicliqueLocalMinimum
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The scale supplied by the factorial bound

With k = n−1, use Stirling's inequality before extracting the
kth root. Keep the factor arising from the square root term.
-/

noncomputable section
namespace Bounds560.Lower
open Finset SimpleGraph Filter Real Bounds560.Local
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {x y : V}
  {k m n : ℕ} {a b c r t u z : ℝ}

def rebate (k : ℕ) := log ((2*π*k)/(exp 1*((k:ℝ)+1)^2))/(k:ℝ)

def bound (k : ℕ) := 2^(k+2)*((k:ℝ)/exp 1)^2*exp (rebate k)

lemma rebate_value (p : 0 < k) :
    exp 1*((k:ℝ)+1)^2*(exp (rebate k))^k = 2*π*k := by
  have h : 0 < (k:ℝ) := by exact_mod_cast p
  unfold rebate
  rw [←exp_nat_mul,mul_div_cancel₀ _ h.ne',exp_log (by positivity),
    mul_div_cancel₀ _ (by positivity)]

lemma power (p : 0 < k) :
    exp 1*((k:ℝ)+1)^2*(bound k)^k ≤ target (k+1) := by
  have s := pow_le_pow_left₀ (by positivity) (Stirling.le_factorial_stirling k) 2
  rw [mul_pow,sq_sqrt (by positivity)] at s
  unfold bound target
  rw [Nat.add_sub_cancel,mul_pow,mul_pow,←pow_mul,←pow_mul,
    show (k+2)*k = (k+1)^2-1 by
      rw [show (k+1)^2 = (k+2)*k+1 by ring,Nat.add_sub_cancel],
    mul_left_comm,rebate_value p]
  rw [←pow_mul,mul_comm k 2] at s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ (2:ℝ)^((k+1)^2-1)))
  exact le_of_eq (by ring)
#print axioms rebate_value
#print axioms power
end Bounds560.Lower
