import ErdosGraph3.LineNoise
import ErdosGraph3.LineLower

/-!
# Decomposing the correlation on the two-step support

The two-step identity gives one average of the residual minus
half its value. A row correction accounts for replacing the
two-step density by its support.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} (B : Screen C)

def tail (x y : V) := C.a.E fun z => B.D x z * B.F z y
def correction (x y : V) := 3*B.loss y-3*B.tail x y

theorem tail_bounds (x y : V) :
    -B.loss x ≤ B.tail x y ∧ B.tail x y ≤ 2*B.loss x := by
  have hi := C.a.mono (f := fun z => B.D x z*B.F z y) (g := fun z => 2*B.D x z)
    (fun z => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by unfold F; linarith only [B.hi z y]) (B.D_lo x z))
  have lo := C.a.mono (f := fun z => (-1)*B.D x z) (g := fun z => B.D x z*B.F z y)
    (fun z => by
      rw [mul_comm (B.D x z)]
      exact mul_le_mul_of_nonneg_right
        (by unfold F; linarith only [B.lo z y]) (B.D_lo x z))
  rw [Law.left] at hi lo
  rw [neg_one_mul] at lo
  exact ⟨lo,hi⟩

theorem correction_sq (x y : V) :
    B.correction x y ^2 ≤ 36*B.loss x ^2 + 12*B.loss y ^2 := by
  obtain ⟨a,b⟩ := B.tail_bounds x y
  have h := B.loss_lo y
  by_cases hc : B.correction x y ≤ 0
  · have w : -B.correction x y ≤ 6*B.loss x := by
      unfold correction
      linarith only [b,h]
    linarith only [pow_le_pow_left₀ (neg_nonneg.mpr hc) w 2,sq_nonneg (B.loss y)]
  have w : B.correction x y ≤ 3*B.loss x+3*B.loss y := by
    unfold correction
    linarith only [a]
  linarith only [pow_le_pow_left₀ (le_of_not_ge hc) w 2,sq_nonneg (3*B.loss x-B.loss y)]

theorem twice_F (x y : V) :
    C.a.E (fun z => C.K x z*B.F z y) =
      B.noise x y + B.rest x y + B.F x y/4 := by
  rw [← B.step_err,← C.twice x (fun z => B.F z y)]
  have e (u : V) :
      (C.step u).E (fun z => B.F z y) = B.err u y - (1/2)*B.F u y := by
    change C.move B.F u y = _
    rw [B.err_eq]
    ring
  have h := (C.step x).congr e
  rw [Law.sub,Law.left] at h
  change C.move (C.move B.F) x y =
    C.move B.err x y - (1/2)*C.move B.F x y at h
  change C.move (C.move B.F) x y = _
  linarith only [h,B.err_eq x y]

theorem Z_formula (x y : V) : B.Z x y =
    3*p*(B.noise x y+B.rest x y+B.F x y/4) - 3*B.tail x y - B.μ y := by
  have e (z : V) : B.F x z * B.F y z =
      3*p*(C.K x z*B.F z y) - 3*(B.D x z*B.F z y) - B.F y z := by
    rw [B.F_sym z y,D,F,show C.square.K = C.K from rfl]
    ring
  have h := C.a.congr e
  rw [Law.sub,Law.sub,Law.left,Law.left,B.twice_F,B.mean_F] at h
  exact h

theorem on_support {x y : V} (h : B.S x y = 1) :
    B.Z x y-1/2 =
      3*p*B.noise x y + B.correction x y - 1/1000 + 3*p*B.rest x y := by
  rw [B.Z_formula,B.μ_eq,F,h,correction]
  unfold p
  ring

end Screen

#print axioms Screen.correction_sq
#print axioms Screen.twice_F
#print axioms Screen.on_support
end Bounds934
