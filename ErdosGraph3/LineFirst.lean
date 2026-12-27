import ErdosGraph3.LineGram
import ErdosGraph3.LineDeficit

/-!
# Scalar correlations at zero, one and two steps

The mean correlation after two steps is the squared norm of
one averaging step. This makes the residual identity exact
without any errors from longer walks.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} (B : Screen C)

def z := 3*B.s-1
def A0 := C.a.J (fun x y => B.F x y ^ 2)
def A1 := C.a.J (fun x y => C.w x y * B.Z x y)
def A2 := C.a.J (fun x y => C.K x y * B.Z x y)

theorem z_eq : B.z = 1/500-3*B.δ := by
  rw [B.δ_eq]
  unfold z p
  ring

theorem F_sq (x y : V) : B.F x y^2 = 1+3*B.S x y := by
  unfold F
  rcases B.binary x y with h|h <;> rw [h] <;> norm_num

theorem zero : B.A0 = 2+B.z := by
  have he := C.a.jcongr B.F_sq
  rw [Law.jadd,Law.jconst,Law.jleft] at he
  unfold A0 z s
  linarith only [he]

theorem form_mean (H : V → V → ℝ) :
    C.a.E (fun z => C.form H (fun x => B.F x z)) =
      C.a.J (fun x y => H x y * B.Z x y) := by
  unfold Chain.form
  rw [C.a.through]
  simp only [Law.left,Z]

theorem one : B.A1 = -1-2*B.z+9*B.q := by
  unfold A1
  rw [← B.form_mean]
  simp only [C.form_w,Chain.act]
  rw [C.a.commute C.a]
  have e (x y : V) : B.F x y * (C.step x).E (fun z => B.F z y) =
      1-3*B.S x y-3*B.L x y+9*(B.S x y*B.L x y) := by
    change B.F x y * C.move B.F x y = _
    rw [B.move_F,F]
    ring
  have he := C.a.jcongr e
  rw [Law.jadd,Law.jsub,Law.jsub,Law.jconst,Law.jleft,Law.jleft,Law.jleft,B.L_mean] at he
  unfold z s q Law.J
  unfold s Law.J at he
  dsimp only at he
  linarith only [he]

theorem two : B.A2 = C.a.J (fun x y => C.move B.F x y ^ 2) := by
  unfold A2
  rw [← B.form_mean]
  simp only [C.form_K,Chain.act]
  rw [C.a.commute C.a]
  rfl

theorem first_product : B.A1 = C.a.J (fun x y => B.F x y * C.move B.F x y) := by
  unfold A1
  rw [← B.form_mean]
  simp only [C.form_w,Chain.act]
  rw [C.a.commute C.a]
  rfl

theorem mse_eq : B.mse = B.A2 + B.A1 + (1/4)*B.A0 := by
  have eq (x y : V) : B.err x y ^2 =
      C.move B.F x y ^2 + B.F x y * C.move B.F x y + (1/4)*B.F x y ^2 := by
    rw [B.err_eq]
    ring
  have h := C.a.jcongr eq
  rw [Law.jadd,Law.jadd,Law.jleft,← B.two,← B.first_product] at h
  exact h

theorem A2_bound : B.A2 ≤ 1/2+(7/4)*B.z-9*B.q+9/1000 := by
  linarith only [B.mse_eq,B.one,B.zero,B.mse_le]

theorem edge_lower : 1+4*B.z-18*B.q ≤ B.M C.w := by
  have h := C.a.jmono (f := fun x y => -(1:ℝ)*C.w x y-2*(C.w x y*B.Z x y))
    (g := fun x y => C.w x y * B.Z x y ^2) (fun x y => by
      linarith only [mul_nonneg (C.nn x y) (sq_nonneg (B.Z x y+1))])
  have tot : C.a.J C.w = 1 := by simp only [Law.J,C.row,Law.const]
  rw [Law.jsub,Law.jleft,Law.jleft,tot] at h
  have h₁ := B.one
  unfold A1 at h₁
  unfold M
  linarith only [h,h₁]

end Screen

#print axioms Screen.one
#print axioms Screen.mse_eq
#print axioms Screen.A2_bound
#print axioms Screen.edge_lower
end Bounds934
