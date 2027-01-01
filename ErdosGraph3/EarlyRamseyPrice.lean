import ErdosGraph3.EarlyRamseyLabels

/-!
# Numerical costs of a terminal selection

A chosen vertex restricts the next tail by at most one label,
one binary entry for each earlier choice, and a constant loss.
The charge of an obstruction can also increase when a vertex
of that obstruction is selected. Budget for both effects.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {a k m n p q i j : ℕ} {b d r h u v w y z : ℝ}

def price (q a m : ℕ) : ℝ := 8+q+m+a

lemma price_pos (q a m : ℕ) : 0 < price q a m := by unfold price; positivity

lemma tail_cost (q a m : ℕ) :
    8*q*(2:ℝ)^m ≤ exp (price q a m) := by
  have j : (8:ℝ) ≤ exp 8 := by linarith only [add_one_le_exp 8]
  have u : (q:ℝ) ≤ exp q := by linarith only [add_one_le_exp q]
  have v : (2:ℝ)^m ≤ exp m := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    exact mul_le_of_le_one_right (by positivity) log_two_le
  rw [price,exp_add,exp_add,exp_add]
  exact le_trans (mul_le_mul (mul_le_mul j u (by positivity) (exp_pos _).le)
    v (by positivity) (by positivity)) (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))

lemma risk_cost (q a m : ℕ) :
    8*(a+1:ℝ) ≤ exp (price q a m) := by
  have j : (8:ℝ) ≤ exp 8 := by linarith only [add_one_le_exp 8]
  have w : exp 8 ≤ exp (8+q+m) := exp_le_exp.mpr (by
    linarith only [Nat.cast_nonneg (α := ℝ) q,Nat.cast_nonneg (α := ℝ) m])
  rw [price,exp_add]
  exact mul_le_mul (j.trans w) (add_one_le_exp _) (by positivity) (exp_pos _).le

lemma keep_tail (l : exp (-b*i) ≤ u) (x : u/8 ≤ w) (j : w ≤ v*z)
    (e : 8*v ≤ exp b) (f : 0 ≤ z) : exp (-b*(i+1)) ≤ z := by
  apply le_of_mul_le_mul_left _ (exp_pos b)
  rw [←exp_add,show b + -b*(i+1:ℝ) = -b*i by ring]
  linarith only [l,x,j,mul_le_mul_of_nonneg_right e f]

lemma keep_risk (x : 0 ≤ b) (f : i ≤ m) (l : exp (-b*i) ≤ u) (e : u/8 ≤ w)
    (j : w*z ≤ v*y) (h : 8*v ≤ exp b) (s : 0 ≤ z) (t : 0 ≤ y) :
    z ≤ exp (b*(m+1:ℝ))*y := by
  have o : exp (-b*m) ≤ u := le_trans
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr f) (neg_nonpos.mpr x))) l
  apply le_of_mul_le_mul_left _ (exp_pos (-b*m))
  rw [←mul_assoc,←exp_add,show -b*m+b*(m+1:ℝ) = b by ring]
  linarith only [mul_le_mul_of_nonneg_right (show exp (-b*m) ≤ 8*w by linarith only [o,e]) s,
    j,mul_le_mul_of_nonneg_right h t]

#print axioms tail_cost
#print axioms risk_cost
#print axioms keep_tail
#print axioms keep_risk
end Bounds562.Early
