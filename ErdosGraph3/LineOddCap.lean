import ErdosGraph3.LineRateCap

/-!
# A cap at the next even time

For odd k, split off the transported part of the density and
use the exact weighted mean of F². This puts both parities on
the same scale 16^(-j), which matters for short walks.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem L_weight :
    C.a.J (fun x y => B.L x y*B.F x y ^ 2) = B.s+3*B.q := by
  have e (x y : V) : B.L x y*B.F x y ^ 2 = B.L x y + 3*(B.S x y*B.L x y) := by
    rw [B.centre_sq]; ring
  rw [C.a.jcongr e,Law.jadd,B.L_mean,Law.jleft,q]

theorem L_square {k : ℕ} (hw : W.Realizes k) (hr : r ≤ 17/50) :
    C.a.J (fun x y => B.L x y*B.Z x y ^ 2) ≤
      ((19/10)*(1/4)^k)*(B.s+3*B.q) + 442*gap r := by
  have e (x y : V) :
      B.L x y*B.Z x y ^ 2 ≤ ((19/10)*(1/4)^k)*(B.L x y*B.F x y ^ 2) +
      (21/4)*B.remainder k x y ^ 2 + 54*B.signedTail x y ^ 2 + 13*B.rowMean y ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (B.independent_point hw hr x y) (B.L_lo x y)
    have b (z : ℝ) := mul_le_of_le_one_left (sq_nonneg z) (B.L_hi x y)
    linarith only [a,b (B.remainder k x y),b (B.signedTail x y),b (B.rowMean y)]
  have h := C.a.jmono e
  rw [Law.jadd,Law.jadd,Law.jadd,Law.jleft,Law.jleft,Law.jleft,Law.jleft,
    B.L_weight,Law.jcol] at h
  linarith only [h,B.remainder_sq k,B.tail_total hr,B.mean_total hr]

theorem rate_odd {j k : ℕ} (hw : W.Realizes k) (hi : 2*j=k+1) (hr : r ≤ 17/50)
    (he : gap r ≤ 1/1000) :
    B.rate j ≤ 2*(1/4)^k + 1356*gap r := by
  have pt (x y : V) :
      r*(C.carry 1 W.K x y*B.Z x y ^ 2) ≤
        B.L x y*B.Z x y ^ 2 + 5*C.carry 1 B.D x y := by
    rw [← mul_assoc,B.carry_split,add_mul]
    exact add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (B.gram_cap hr x y) (C.carry_nn B.D_lo 1 x y)).trans_eq
        (mul_comm _ _))
  have h := C.a.jmono pt
  rw [Law.jleft,Law.jadd,Law.jleft,C.carry_mean] at h
  change r*B.M (C.carry 1 W.K) ≤ C.a.J (fun x y => B.L x y*B.Z x y ^ 2)+5*B.δ at h
  rw [← B.rate_time hw hi] at h
  have lo : 1/3 ≤ r := by
    have n := B.budget_nn
    unfold gap at n; linarith only [n]
  have e : 19/10*(B.s+3*B.q) ≤ 2/3 := by
    linarith only [B.δ_eq,B.δ_lo,B.budget,hr,he]
  have a := mul_le_mul_of_nonneg_left e (show 0 ≤ (1/4:ℝ)^k by positivity)
  have z : 0 ≤ B.rate j := C.a.jnn fun _ _ => C.energy_nn _
  linarith only [h,B.L_square hw hr,a,B.budget,B.q_lo,mul_le_mul_of_nonneg_right lo z]

theorem rate_scaled {j k i : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i) (heven : i ≤ 1)
    (hr : r ≤ 17/50) (he : gap r ≤ 1/1000) :
    16^j*B.rate j ≤ 12+1356*16^j*gap r := by
  have e : (16:ℝ)^j*(1/4)^k = 4^i := by
    rw [show (16:ℝ)^j=4^(2*j) by rw [pow_mul]; norm_num,hi,pow_add,mul_right_comm,← mul_pow]
    norm_num
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [pow_zero] at e
    have a := mul_le_mul_of_nonneg_left (B.rate_upper hw hi hr) (show 0 ≤ (16:ℝ)^j by positivity)
    linarith only [e,a]
  rw [pow_one] at e
  have a := mul_le_mul_of_nonneg_left (B.rate_odd hw hi hr he) (show 0 ≤ (16:ℝ)^j by positivity)
  linarith only [e,a]

end Screen

#print axioms Screen.L_weight
#print axioms Screen.rate_odd
#print axioms Screen.rate_scaled
end Bounds934
