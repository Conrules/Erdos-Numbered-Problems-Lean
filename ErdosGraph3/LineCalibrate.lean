import ErdosGraph3.LineTrade
import ErdosGraph3.LineRateCap
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Calibrating the moment growth factor

For u ≥ 1, a budget with 30 A² ε ≤ u and 24u ≤ A
forces a mean square bias of at least 1/(19u). Consequently
sixteen times the ratio of the first two even moments is
at least 1 + 1/u.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

theorem bias_minimum {u A r w e : ℝ}
    (hu : 1 ≤ u) (hr : r ≤ 17/50)
    (he : 30*A^2*e ≤ u)
    (ht : u*(1-r) ≤ u*(4+(9/2)*u)*w + (25/4)*A^2*e) :
    1 ≤ 19*u*w := by
  by_contra! h
  have a := mul_le_mul_of_nonneg_left hr (show 0 ≤ u by linarith only [hu])
  have b := mul_le_mul_of_nonneg_left h.le (show 0 ≤ 4+(9/2)*u by linarith only [hu])
  linarith only [a,b,hu,he,ht]

theorem small_product {u A e : ℝ}
    (hu : 1 ≤ u) (ha : 24*u ≤ A) (he : 0 ≤ e) (h : 30*A^2*e ≤ u) :
    10000*u*e ≤ 1 := by
  have up : 0 < u := by linarith only [hu]
  have m := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ 24*u by positivity) ha 2) he
  apply le_of_mul_le_mul_left _ up
  linarith only [m,h,mul_nonneg (sq_nonneg u) he]

theorem ratio_minimum {u e w m d : ℝ} (hu : 1 ≤ u) (he : 0 ≤ e)
    (hs : 10000*u*e ≤ 1) (hw : 1 ≤ 19*u*w)
    (hm : 1/4+5*w-77*e ≤ m) (hd : d ≤ 4+9*e) :
    ((1+1/u)/16)*d ≤ m := by
  have up : 0 < u := by linarith only [hu]
  have a := mul_le_mul_of_nonneg_left hm up.le
  have b := mul_le_mul_of_nonneg_left hd up.le
  have c := mul_le_mul_of_nonneg_right hu he
  apply le_of_mul_le_mul_left _ up
  rw [← mul_assoc,← mul_div_assoc,mul_add,mul_one,mul_one_div,div_self up.ne']
  linarith only [a,b,c,hd,hw,hs]

theorem time_allows (j : ℕ) (hj : 5 ≤ j) : 24*(j:ℝ) ≤ 4^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have a : (5:ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,a]

#print axioms bias_minimum
#print axioms small_product
#print axioms ratio_minimum
#print axioms time_allows
end Bounds934
