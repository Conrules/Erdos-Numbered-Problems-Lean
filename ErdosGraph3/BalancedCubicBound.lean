import ErdosGraph3.BalancedCubicUpper

/-!
# Quantitative upper bound in the usual exponents

The coefficient of the second term in the graph bound is
1/2. Compare the estimate with coefficient one in equation
(3.12) of Füredi and Simonovits, arXiv:1306.5167.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

open Bounds1158

lemma power (n k : ℕ) :
    (scale n 3 1)^k = (n:ℝ)^((k:ℝ)/3) := by
  rw [scale,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,pow_one,div_eq_mul_inv,
    mul_comm (k:ℝ)]

theorem upper_three (i : 1728 ≤ n) :
    2*(exPair n 3:ℝ) ≤ (n:ℝ)^((5:ℝ)/3) + (n:ℝ)^((4:ℝ)/3) -
      2/3*(n:ℝ) + 7/3*(n:ℝ)^((2:ℝ)/3) := by
  refine (graph i).trans_eq ?_
  rw [ceiling,root n (by decide : 0 < 3),power,power,power]
  norm_num

theorem upper_box (i : 1728 ≤ n) :
    2*(boxNumber n 2 3:ℝ) ≤ (n:ℝ)^((5:ℝ)/3) + (n:ℝ)^((4:ℝ)/3) -
      2/3*(n:ℝ) + 7/3*(n:ℝ)^((2:ℝ)/3) := by
  rw [equivalent]
  exact upper_three i

#print axioms power
#print axioms upper_three
#print axioms upper_box
end Bounds714.Cubic
