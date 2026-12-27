import ErdosGraph3.LineFineBounds
import ErdosGraph3.LineOddCap

/-!
# A numerical criterion for improvements in the leading coefficient

In this criterion e is the error budget, u sets the scale in
the variance comparison, w is a lower bound on the spread,
and a/16 is the proposed ratio between even moments. Each
finite case can be checked with rational arithmetic.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

def budgetAt (j L D : ℕ) : ℝ := L/((D:ℝ)*16^j)

structure Witness (j : ℕ) (e u w a : ℝ) : Prop where
  small : e ≤ 1/1000
  pos : 0 < u
  scale : 24*u ≤ 4^j
  nonneg : 0 ≤ a
  force : u*(41/20+(27/16)*u)*w +
    (u*Screen.shortCost j+(27/8)*16^j)*e ≤ u*(33/50)
  ratio : (a/16)*(4+9*e) ≤ 1/4+5*w-77*e
  high : 12+1356*16^j*e < (15/4)*a^j

def Saving (j L D : ℕ) := ∃ u w a, Witness j (budgetAt j L D) u w a

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} {r : ℝ} {W : Density C}
    (B : Screen C r W)

theorem witness_spread {j k i : ℕ} {e u w a : ℝ} (hw : W.Realizes k)
    (hi : 2*j=k+i) (hr : r ≤ 17/50) (m : Witness j e u w a) (he : gap r ≤ e) :
    w ≤ B.spread := by
  have h := B.fine_trade hw hi hr m.pos.le m.scale
  have p := m.pos
  have n : 0 ≤ Screen.shortCost j := by unfold Screen.shortCost; positivity
  have y := mul_le_mul_of_nonneg_left he
    (show 0 ≤ u*Screen.shortCost j+(27/8)*16^j by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < u*(41/20+(27/16)*u) by positivity)
  linarith only [m.force,h,y]

include B in
theorem witness_gap {j k i : ℕ} {e u w a : ℝ} (hw : W.Realizes k)
    (hi : 2*j=k+i) (heven : i ≤ 1) (m : Witness j e u w a) :
    e < gap r := by
  by_contra! he
  have n := he.trans m.small
  have hr : r ≤ 17/50 := by unfold gap at n; linarith only [n]
  have z := m.nonneg
  have p : a/16*B.diagSq ≤ B.M C.K := by
    have h : B.diagSq ≤ 4+9*e := by linarith only [B.diag_upper hr,he]
    have b := mul_le_mul_of_nonneg_left h (show 0 ≤ a/16 by positivity)
    linarith only [m.ratio,b,B.star_gram,he,B.witness_spread hw hi hr m he]
  have h := B.rate_power (by positivity) p j
  have g := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 16^j by positivity)
  rw [← mul_assoc,← mul_pow,show 16*(a/16) = a by ring] at g
  have l := B.diag_lower (by linarith only [n])
  have d := mul_le_mul_of_nonneg_left l (show 0 ≤ a^j by positivity)
  have c := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 16^j by positivity)
  linarith only [m.high,B.rate_scaled hw hi heven hr n,g,d,c]

end Screen

#print axioms Screen.witness_spread
#print axioms Screen.witness_gap
end Bounds934
