import ErdosGraph3.PlaneWeightsPeak
import ErdosGraph3.PlaneWeightsBinomial

/-!
# Pointwise estimates after exponential tilting

Bound the binomial coefficients by powers divided by
factorials. Multiplication by exp(s) changes the Poisson
parameter from kβ to kβ exp(1+β), including the error
from the finite number of steps.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

lemma tilted (a : 0 ≤ β) (b : β ≤ 1) (u : s ≤ k) :
    coeff β k s * exp s ≤ exp (-(k*β)) * term (k*β*exp (1+β)) s := by
  have g : 1-β ≤ exp (-β) := by linarith only [add_one_le_exp (-β)]
  have l : (k.choose s:ℝ) ≤ (k:ℝ)^s/(s.factorial:ℝ) := Nat.choose_le_pow_div _ _
  have e : exp (-β)^(k-s)*exp s = exp (-(k*β))*exp (1+β)^s := by
    rw [← exp_nat_mul,← exp_nat_mul,Nat.cast_sub u,← exp_add,← exp_add]
    congr 1
    ring
  unfold coeff
  calc
    _ ≤ (k:ℝ)^s/(s.factorial:ℝ)*β^s*exp (-β)^(k-s)*exp s := by
      have : 0 ≤ 1-β := sub_nonneg.mpr b
      gcongr
    _ = _ := by
      rw [mul_assoc _ (exp (-β)^(k-s)),e,term,mul_pow,mul_pow]
      ring

lemma tilted_peak (a : 0 ≤ β) (b : β ≤ 1) (u : s ≤ k) (v : 0 < y)
    (r : y^2 ≤ k*β*exp (1+β)) :
    y * (coeff β k s * exp s) ≤ exp (1+k*β*exp (1+β)-k*β) := by
  have x := lt_of_lt_of_le (by positivity : 0 < y^2) r
  refine (mul_le_mul_of_nonneg_left (tilted a b u) v.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (peak x v r s) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring
#print axioms tilted
#print axioms tilted_peak
end Bounds1159.Greedy
