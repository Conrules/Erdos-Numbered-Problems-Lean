import ErdosGraph3.LineCover
import ErdosGraph3.LineQuadratic

/-!
# Averaging the local error bounds

The support step in both directions is dominated by the
three-step walk density multiplied by p. Besides the usual
mean-square estimate we control the error away from the
support weighted by the probability of stepping into it.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} (B : Screen C)

def U (x y : V) := p*C.move C.K x y

def cost (x y : V) :=
  3/2*U (C := C) x y - (1/4)*(B.L x y+B.L y x) - (1/2)*(1-B.S x y)

def weighted (x y : V) := (1-B.S x y)*B.L x y*(B.err x y)^2

def mse := C.a.J (fun x y => B.err x y ^ 2)

theorem mean_U (C : Chain V) : C.a.J (U (C := C)) = p := by
  change C.a.J (fun x y => p*C.move C.K x y) = _
  rw [Law.jleft,C.move_J]
  simp only [Law.J,C.row_K,Law.const,mul_one]

theorem mean_cost : C.a.J B.cost = 1/1000 := by
  change C.a.J (fun x y => 3/2*U (C := C) x y - (1/4)*(B.L x y+B.L y x) -
    (1/2)*(1-B.S x y)) = _
  rw [Law.jsub,Law.jsub,Law.jleft,Law.jleft,Law.jadd,← C.a.jswap B.L,
    B.L_mean,mean_U,Law.jleft,Law.jsub,Law.jconst]
  unfold s p
  ring

theorem three (x y : V) :
    B.G x y + B.S x y*B.L x y ≤ U (C := C) x y - (1/2)*(1-B.S x y) ∧
    B.G x y + (1/18)*((B.err x y)^2+(B.err y x)^2) ≤ B.cost x y ∧
    B.G x y + B.S x y*B.L x y + (1/9)*(B.weighted x y+B.weighted y x) ≤
      B.cost x y := by
  rw [B.G_formula]
  unfold cost weighted err U
  rw [B.sym y x]
  have hr := B.move_K y x
  rw [C.cube_sym y x] at hr
  exact local_error (B.L_lo x y) (B.L_lo y x) (B.L_hi x y)
    (B.L_hi y x) (B.move_K x y) hr (B.binary x y)

theorem deficit : B.q + (1/2)*B.δ ≤ 1/1000 := by
  have h := C.a.jmono fun x y => (B.three x y).1
  rw [Law.jadd,Law.jsub,mean_U,Law.jleft,Law.jsub,Law.jconst] at h
  rw [B.δ_eq]
  have := B.G_nn
  unfold q s
  unfold p at h ⊢
  linarith only [h,this]

theorem mse_le : B.mse ≤ 9/1000 := by
  have h := C.a.jmono fun x y => (B.three x y).2.1
  rw [Law.jadd,Law.jleft,Law.jadd,← C.a.jswap (fun x y => B.err x y ^ 2),B.mean_cost] at h
  unfold mse
  linarith only [h,B.G_nn]

theorem weighted_le : C.a.J B.weighted ≤ (9/2)*(1/1000-B.q) := by
  have h := C.a.jmono fun x y => (B.three x y).2.2
  rw [Law.jadd,Law.jadd,Law.jleft,Law.jadd,← C.a.jswap B.weighted,B.mean_cost] at h
  unfold q
  linarith only [h,B.G_nn]

end Screen

#print axioms Screen.deficit
#print axioms Screen.mse_le
#print axioms Screen.weighted_le
end Bounds934
