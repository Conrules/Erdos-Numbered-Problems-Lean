import ErdosGraph3.PlaneWeightsSteps

/-!
# Growth of the penalty on uncovered blocks

The cost of a missed block grows by 1+β per step.
The total loss in the logarithm relative to kβ is
at most 1/100.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

lemma exponential_floor (n : ℕ) (x : ℝ) :
    (27/10:ℝ)^n * (1-x) ≤ exp (n-x) := by
  rw [sub_eq_add_neg (n:ℝ),exp_add,show exp (n:ℝ) = exp 1^n by rw [←exp_nat_mul,mul_one]]
  refine le_trans (mul_le_mul_of_nonneg_left
    (by linarith only [add_one_le_exp (-x)] : 1-x ≤ exp (-x)) (by positivity :
      0 ≤ (27/10:ℝ)^n)) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (by linarith only [exp_one_gt_d9]) _) (exp_pos _).le

lemma log_step (a : 0 ≤ β) : β-β^2 ≤ log (1+β) := by
  have p : 0 < 1+β := by positivity
  refine le_trans ?_ (one_sub_inv_le_log_of_pos p)
  rw [le_sub_comm,←one_div,div_le_iff₀ p]
  nlinarith [show 0 ≤ β^3 by positivity]

lemma growth (p : 0 < x) (a : 0 ≤ β) (e : k*β = log x+4)
    (c : (log x+4)*β ≤ 1/100) : 36*x ≤ (1+β)^k := by
  have l : 36 ≤ exp (4-1/100) := by
    have d := exponential_floor 4 (1/100)
    norm_num at d
    linarith
  refine (mul_le_mul_of_nonneg_right l p.le).trans ?_
  rw [←exp_log p,←exp_add,←exp_log (by positivity : 0 < (1+β)^k),log_pow]
  apply exp_le_exp.mpr
  have b := mul_le_mul_of_nonneg_left (log_step a) (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_sub,sq,←mul_assoc (k:ℝ) β β,e] at b
  linarith only [b,c]
#print axioms exponential_floor
#print axioms log_step
#print axioms growth
end Bounds1159.Greedy
