import ErdosGraph3.PlaneRepairCost
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rounding the charge to an integer

With m requested blocks and m^d n² ≤ n^d choose
r = 1 + (2 log n)/d. Then every charge is strictly
less than d, as exp(1) < 3 ≤ d.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {r x y z : ℝ}

lemma exponential_bound (p : 0 < n) (a : 3 ≤ d) (b : m^d*n^2 ≤ n^d) :
    (m:ℝ)*(exp (1+2*log n/d)/n) + 2*log n < (1+2*log n/d)*d := by
  have v : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have w : (d:ℝ)*(2*log n/d) = 2*log n := mul_div_cancel₀ _ v.ne'
  have e : (m:ℝ)*exp (2*log n/d) ≤ (n:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : d ≠ 0)).mp
    rw [mul_pow,← exp_nat_mul,w,two_mul,exp_add,exp_log (by positivity),←sq]
    exact_mod_cast b
  have y := mul_le_mul_of_nonneg_left e (exp_pos 1).le
  have t : (m:ℝ)*(exp (1+2*log n/d)/n) ≤ exp 1 := by
    rw [exp_add,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    linarith only [y]
  have j : exp 1 < (d:ℝ) :=
    exp_one_lt_three.trans_le (by exact_mod_cast a)
  linarith only [w,t,j]
#print axioms exponential_bound
end Bounds1159
