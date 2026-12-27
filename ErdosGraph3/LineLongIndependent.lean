import ErdosGraph3.LineCorrelate

/-!
# An independent mean square bound

Separate the four terms of the correlation formula with rational
weights. The leading term decays by a factor of four per step.
All the other terms cost a constant times the budget.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem weighted_four (x y z v : ℝ) :
    (x+y-z-v)^2 ≤ (9/5)*x^2 + 5*y^2 + 6*z^2 + 13*v^2 := by
  let t := x+y-z-v
  have a := sq_nonneg (x-(5/9)*t)
  have b := sq_nonneg (y-(1/5)*t)
  have c := sq_nonneg (z+(1/6)*t)
  have d := sq_nonneg (v+(1/13)*t)
  have e := sq_nonneg t
  unfold t at a b c d e
  linarith only [a,b,c,d,e]

theorem independent_point {k : ℕ} (hw : W.Realizes k) (hr : r ≤ 17/50) (x y : V) :
    B.Z x y ^ 2 ≤ ((19/10)*(1/4)^k)*B.F x y ^ 2 +
      (21/4)*B.remainder k x y ^ 2 + 54*B.signedTail x y ^ 2 + 13*B.rowMean y ^ 2 := by
  have n := B.budget_nn
  have l : 0 ≤ r := by unfold gap at n; linarith only [n]
  have t := pow_le_pow_left₀ l hr 2
  have a := mul_le_mul_of_nonneg_right t (show 0 ≤ (1/4:ℝ)^k * B.F x y ^ 2 by positivity)
  have b := mul_le_mul_of_nonneg_right t (sq_nonneg (B.remainder k x y))
  rw [B.correlation hw]
  apply (weighted_four _ _ _ _).trans
  have e : ((-1/2:ℝ)^k)^2 = (1/4)^k := by rw [← pow_mul,mul_comm k,pow_mul]; norm_num
  rw [mul_pow,mul_pow,e]
  linarith only [a,b,show 0 ≤ (1/4:ℝ)^k * B.F x y ^ 2 by positivity,
    sq_nonneg (B.remainder k x y)]

theorem independent_hi {k : ℕ} (hw : W.Realizes k) (hr : r ≤ 17/50) :
    B.independent ≤ 4*(1/4)^k + 442*gap r := by
  have h := C.a.jmono (B.independent_point hw hr)
  rw [Law.jadd,Law.jadd,Law.jadd,Law.jleft,Law.jleft,Law.jleft,Law.jleft,Law.jcol] at h
  have e := mul_le_mul_of_nonneg_left (B.centre_upper hr)
    (show (0:ℝ) ≤ (1/4)^k by positivity)
  unfold independent
  linarith only [e,h,B.remainder_sq k,B.tail_total hr,B.mean_total hr,
    show (0:ℝ) ≤ (1/4)^k by positivity]

end Screen

#print axioms Screen.weighted_four
#print axioms Screen.independent_hi
end Bounds934
