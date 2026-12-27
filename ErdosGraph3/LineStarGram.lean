import ErdosGraph3.LineLongUpper
import ErdosGraph3.LineGram
import ErdosGraph3.LineTipDrift

/-!
# From the star to the two-step Gram moment

The bias is an affine function of the correlation of the two
tips up to a correction of small mean absolute value. Its mean
is nonnegative. Its mean square therefore forces the two-step
Gram moment above one quarter.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def charge (x u v : V) := B.loss x + (2/3)*(B.loss u+B.loss v) +
  (14/9)*gap r + 2*B.leak x u v

theorem charge_nn (x u v : V) : 0 ≤ B.charge x u v := by
  have := B.loss_lo x
  have := B.loss_lo u
  have := B.loss_lo v
  have := B.budget_nn
  have := (B.leak_range x u v).1
  unfold charge
  positivity

theorem charge_mean : C.star B.charge ≤ (56/9)*gap r := by
  change C.star (fun x u v => B.loss x + (2/3)*(B.loss u+B.loss v) +
    (14/9)*gap r + 2*B.leak x u v) ≤ _
  rw [C.star_add,C.star_add,C.star_add,C.star_root,C.star_left,
    C.star_add,C.star_first,C.star_last,C.stationary,B.mean_loss,C.star_const,C.star_left]
  linarith only [B.budget,B.leak_mean,B.q_lo]

theorem gram_overlap (u v : V) :
    B.Z u v = 9*B.overlap u v - 3*(B.size u+B.size v) + 1 := by
  have e (y : V) : B.F u y * B.F v y =
      9*(B.S u y*B.S v y) - 3*(B.S u y+B.S v y) + 1 := by
    unfold F; ring
  rw [Z,C.a.congr e,Law.add,Law.sub,Law.left,Law.left,Law.add,Law.const]
  rfl

theorem gram_bias (x u v : V) :
    B.bias x u v = (4/9)*(B.Z u v-1/2) +
      B.charge x u v - (28/9)*gap r := by
  rw [B.bias_eq,B.drift_eq,B.gram_overlap,charge,B.loss_eq,B.loss_eq,B.loss_eq]
  unfold gap
  ring

theorem bias_abs (x u v : V) : |B.bias x u v| ≤ 1 := by
  have e := C.a.sq (B.pair x u v)
  have h : B.bias x u v ^ 2 ≤ 1 := e.trans (B.pair_energy_le x u v)
  exact abs_le.mpr ⟨by nlinarith only [h,sq_nonneg (B.bias x u v+1)],
    by nlinarith only [h,sq_nonneg (B.bias x u v-1)]⟩

theorem tip_point (x u v : V) :
    (1/4) + (9/4)*B.bias x u v + (81/16)*(B.bias x u v ^ 2) -
      (99/8)*B.charge x u v ≤ B.Z u v ^ 2 := by
  let a := (1/2:ℝ)+(9/4)*B.bias x u v
  have b := B.gram_bias x u v
  have d := B.budget_nn
  have e : -(9/4)*B.charge x u v ≤ B.Z u v - a ∧
      B.Z u v - a ≤ (9/4)*B.charge x u v := by
    have h : (14/9)*gap r ≤ B.charge x u v := by
      unfold charge
      linarith only [B.loss_lo x,B.loss_lo u,B.loss_lo v,(B.leak_range x u v).1]
    unfold a
    constructor <;> linarith only [h,b,d]
  have ha : -11/4 ≤ a ∧ a ≤ 11/4 := by
    obtain ⟨l,h⟩ := abs_le.mp (B.bias_abs x u v)
    unfold a; constructor <;> linarith only [l,h]
  have i := mul_nonneg (sub_nonneg.mpr e.1) (sub_nonneg.mpr ha.1)
  have j := mul_nonneg (sub_nonneg.mpr e.2) (sub_nonneg.mpr ha.2)
  have t := sq_nonneg (B.Z u v - a)
  unfold a at i j t
  linarith only [i,j,t]

theorem star_gram :
    (1/4) + 5*B.spread - 77*gap r ≤ B.M C.K := by
  have h := C.star_mono B.tip_point
  rw [C.star_sub,C.star_add,C.star_add,C.star_const,C.star_left,
    C.star_left,C.star_left,C.star_tips] at h
  have z := B.spread_nn
  unfold spread at z ⊢
  unfold M
  linarith only [h,z,B.charge_mean,B.bias_nonneg]

end Screen

#print axioms Screen.charge_mean
#print axioms Screen.gram_bias
#print axioms Screen.tip_point
#print axioms Screen.star_gram
end Bounds934
