import ErdosGraph3.LineResidual

/-!
# Approximating the Gram kernel by a transported row

The correction from the difference between density and support
is controlled by its row mass. This costs a constant times the
budget in mean square, as does the centring correction.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def signedTail (x y : V) := C.a.E fun z => B.D x z * B.F z y
def rowMean (x : V) := 3*B.size x-1

theorem mean_row (x : V) : C.a.E (B.F x) = B.rowMean x := by
  change C.a.E (fun y => 3*B.S x y-1) = _
  rw [Law.sub,Law.left,Law.const,rowMean,size]

theorem tail_cap (x y : V) : |B.signedTail x y| ≤ 2*B.loss x := by
  have a := C.a.mono fun z => mul_le_mul_of_nonneg_left (B.centre_range z y).1 (B.D_lo x z)
  have b := C.a.mono fun z => mul_le_mul_of_nonneg_left (B.centre_range z y).2 (B.D_lo x z)
  rw [Law.right] at a b
  have c := B.loss_lo x
  unfold signedTail loss
  unfold loss at c
  exact abs_le.mpr ⟨by linarith only [a,c],by linarith only [b]⟩

theorem tail_total (hr : r ≤ 17/50) :
    C.a.J (fun x y => B.signedTail x y ^ 2) ≤ 3*gap r := by
  have h (x y : V) : B.signedTail x y ^ 2 ≤ (7/5)*B.loss x := by
    have a := pow_le_pow_left₀ (abs_nonneg _) (B.tail_cap x y) 2
    rw [sq_abs] at a
    have m := mul_le_mul_of_nonneg_right ((B.loss_hi x).trans hr) (B.loss_lo x)
    linarith only [a,m,B.loss_lo x]
  have t := C.a.jmono h
  rw [Law.jleft,Law.jrow,B.mean_loss] at t
  linarith only [t,B.budget,B.q_lo,B.budget_nn]

theorem mean_total (hr : r ≤ 17/50) :
    C.a.E (fun x => B.rowMean x ^ 2) ≤ 7*gap r := by
  have e (x : V) : B.rowMean x ^ 2 ≤ (31/10)*B.loss x + 4*gap r ^ 2 := by
    have t : B.rowMean x = 2*gap r - 3*B.loss x := by
      rw [rowMean,gap,B.loss_eq]; ring
    have a := mul_le_mul_of_nonneg_right ((B.loss_hi x).trans hr) (B.loss_lo x)
    have b := mul_nonneg B.budget_nn (B.loss_lo x)
    rw [t]
    linarith only [a,b,B.loss_lo x]
  have m := C.a.mono e
  rw [Law.add,Law.left,Law.const,B.mean_loss] at m
  have l : gap r ≤ 1/100 := by unfold gap; linarith only [hr]
  have t := mul_le_mul_of_nonneg_right l B.budget_nn
  linarith only [m,t,B.budget,B.q_lo,B.budget_nn]

theorem correlation {k : ℕ} (hw : W.Realizes k) (x y : V) :
    B.Z x y = (3*r*(-1/2)^k)*B.F x y + (3*r)*B.remainder k x y -
      3*B.signedTail x y - B.rowMean y := by
  have e (z : V) : B.F x z * B.F y z =
      (3*r)*(W.K x z*B.F z y) - 3*(B.D x z*B.F z y) - B.F y z := by
    rw [B.F_sym z y,D,F]; ring
  have t := C.a.congr e
  rw [Law.sub,Law.sub,Law.left,Law.left,← hw (fun z => B.F z y) x,B.mean_row] at t
  unfold Z remainder signedTail Chain.carry
  linarith only [t]

end Screen

#print axioms Screen.tail_total
#print axioms Screen.mean_total
#print axioms Screen.correlation
end Bounds934
