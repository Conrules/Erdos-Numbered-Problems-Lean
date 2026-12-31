import ErdosGraph3.PlaneWeightsGrowth

/-!
# Upper bound for the tilted exponent

The product tβ controls the error introduced by the
finite number of steps. The remaining fixed cost absorbs
the factor 16 times the sum of the geometric majorants.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

lemma exp_step (a : 0 ≤ β) (b : β ≤ 1/2) : exp β ≤ 1+2*β := by
  have h : 1-β ≤ exp (-β) := by linarith only [add_one_le_exp (-β)]
  rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)] at h
  apply le_of_mul_le_mul_left _ (show 0 < 1-β by linarith)
  nlinarith

lemma upper_exponent (u : 0 ≤ t) (a : 0 ≤ β) (b : β ≤ 1/2)
    (c : t*β ≤ 1/100) : 1+t*exp (1+β)-t ≤ (exp 1-1)*(t-4)+403/50 := by
  have p : exp 1 < 11/4 := by linarith only [exp_one_lt_d9]
  have h := mul_le_mul_of_nonneg_left c (exp_pos 1).le
  have w := mul_le_mul_of_nonneg_left (exp_step a b) (mul_nonneg u (exp_pos 1).le)
  rw [exp_add]
  linarith only [h,p,w]

lemma fixed_cost : 128 ≤ exp (247/50) := by
  have d := exponential_floor 5 (3/50)
  norm_num at d
  linarith
#print axioms exp_step
#print axioms upper_exponent
#print axioms fixed_cost
end Bounds1159.Greedy
