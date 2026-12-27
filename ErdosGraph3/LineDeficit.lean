import ErdosGraph3.LineCover
import ErdosGraph3.LineQuadratic

/-!
# Averaging the local error bounds

The support step in both directions is dominated by the
next walk density multiplied by r. Besides the usual
mean-square estimate we control the error away from the
support weighted by the probability of stepping into it.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} {r : ℝ} {W : Density C} (B : Screen C r W)

def U (r : ℝ) (W : Density C) (x y : V) := r*C.move W.K x y

def cost (x y : V) :=
  3/2*U r W x y - (1/4)*(B.L x y+B.L y x) - (1/2)*(1-B.S x y)

def weighted (x y : V) := (1-B.S x y)*B.L x y*(B.err x y)^2

def mse := C.a.J (fun x y => B.err x y ^ 2)

theorem mean_U (r : ℝ) (W : Density C) : C.a.J (U r W) = r := by
  change C.a.J (fun x y => r*C.move W.K x y) = _
  rw [Law.jleft,C.move_J]
  simp only [Law.J,W.steady,Law.const,mul_one]

theorem mean_cost : C.a.J B.cost = gap r := by
  change C.a.J (fun x y => 3/2*U r W x y - (1/4)*(B.L x y+B.L y x) -
    (1/2)*(1-B.S x y)) = _
  rw [Law.jsub,Law.jsub,Law.jleft,Law.jleft,Law.jadd,← C.a.jswap B.L,
    B.L_mean,mean_U,Law.jleft,Law.jsub,Law.jconst]
  unfold s gap
  ring

theorem three (x y : V) :
    B.G x y + B.S x y*B.L x y ≤ U r W x y - (1/2)*(1-B.S x y) ∧
    B.G x y + (1/18)*((B.err x y)^2+(B.err y x)^2) ≤ B.cost x y ∧
    B.G x y + B.S x y*B.L x y + (1/9)*(B.weighted x y+B.weighted y x) ≤
      B.cost x y := by
  rw [B.G_formula]
  unfold cost weighted err U
  rw [B.sym y x]
  have hr := B.move_K y x
  rw [W.commute y x] at hr
  exact local_error (B.L_lo x y) (B.L_lo y x) (B.L_hi x y)
    (B.L_hi y x) (B.move_K x y) hr (B.binary x y)

theorem slack : C.a.J B.G + B.q + (1/2)*B.δ ≤ gap r := by
  have h := C.a.jmono fun x y => (B.three x y).1
  rw [Law.jadd,Law.jsub,mean_U,Law.jleft,Law.jsub,Law.jconst] at h
  rw [B.δ_eq]
  unfold q s gap
  linarith only [h]

theorem budget : B.q + (1/2)*B.δ ≤ gap r := by
  linarith only [B.slack,B.G_nn]

theorem mse_gap : B.mse ≤ 9*gap r := by
  have h := C.a.jmono fun x y => (B.three x y).2.1
  rw [Law.jadd,Law.jleft,Law.jadd,← C.a.jswap (fun x y => B.err x y ^ 2),B.mean_cost] at h
  unfold mse
  linarith only [h,B.G_nn]

theorem weighted_gap : C.a.J B.weighted ≤ (9/2)*(gap r-B.q) := by
  have h := C.a.jmono fun x y => (B.three x y).2.2
  rw [Law.jadd,Law.jadd,Law.jleft,Law.jadd,← C.a.jswap B.weighted,B.mean_cost] at h
  unfold q
  linarith only [h,B.G_nn]

theorem deficit (B : Screen C) : B.q + (1/2)*B.δ ≤ 1/1000 := by
  convert B.budget using 1
  norm_num [gap,p]

theorem mse_le (B : Screen C) : B.mse ≤ 9/1000 := by
  convert B.mse_gap using 1
  norm_num [gap,p]

theorem weighted_le (B : Screen C) : C.a.J B.weighted ≤ (9/2)*(1/1000-B.q) := by
  convert B.weighted_gap using 1
  norm_num [gap,p]

end Screen

#print axioms Screen.slack
#print axioms Screen.weighted_gap

#print axioms Screen.deficit
#print axioms Screen.mse_le
#print axioms Screen.weighted_le
end Bounds934
