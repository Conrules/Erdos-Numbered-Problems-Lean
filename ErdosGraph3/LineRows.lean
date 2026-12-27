import ErdosGraph3.LineFirst

/-!
# Row averages and correlation bounds

The row average of F equals 1/500 minus three times the row
deficit. We keep its contribution to the constant and diagonal
terms of the second moment instead of bounding them separately.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} (B : Screen C)

def μ (x : V) := 3*B.size x-1
def ms := C.a.E (fun x => B.μ x ^ 2)

theorem mean_F (x : V) : C.a.E (B.F x) = B.μ x := by
  change C.a.E (fun y => 3*B.S x y-1) = _
  rw [Law.sub,Law.left,Law.const]
  rfl

theorem μ_eq (x : V) : B.μ x = 1/500 - 3*B.loss x := by
  rw [B.loss_eq]
  unfold μ p
  ring

theorem μ_mean : C.a.E B.μ = B.z := by
  change C.a.E (fun x => 3*B.size x-1) = _
  rw [Law.sub,Law.left,Law.const,B.mean_size]
  rfl

theorem ms_le : B.ms ≤ 9*p*B.δ+(1/500)^2 := by
  have e (x : V) : B.μ x ^ 2 ≤ 9*p*B.loss x + (1/500)^2 := by
    rw [B.μ_eq]
    have h := mul_le_mul_of_nonneg_right (B.loss_hi x) (B.loss_lo x)
    unfold p at h ⊢
    linarith only [h,B.loss_lo x]
  have h := C.a.mono e
  rw [Law.add,Law.left,Law.const,B.mean_loss] at h
  exact h

theorem Z_self (x : V) : B.Z x x = 2+B.μ x := by
  have e (y : V) : B.F x y * B.F x y = 1+3*B.S x y :=
    (pow_two _).symm.trans (B.F_sq x y)
  have h := C.a.congr e
  rw [Law.add,Law.const,Law.left] at h
  unfold Z μ size
  linarith only [h]

theorem Z_bounds (x y : V) :
    -251/250 ≤ B.Z x y ∧ B.Z x y ≤ 1001/500 := by
  have ex := B.size_hi x
  have ey := B.size_hi y
  unfold p at ex ey
  constructor
  · have e (z : V) : 1-3*B.S x z-3*B.S y z ≤ B.F x z * B.F y z := by
      unfold F
      linarith only [mul_nonneg (B.lo x z) (B.lo y z)]
    have h := C.a.mono e
    rw [Law.sub,Law.sub,Law.const,Law.left,Law.left] at h
    unfold size at ex ey
    unfold Z
    linarith only [ex,ey,h]
  have e (z : V) : B.F x z * B.F y z ≤ (1/2)*(B.F x z*B.F x z+B.F y z*B.F y z) := by
    linarith only [sq_nonneg (B.F x z-B.F y z)]
  have h := C.a.mono e
  rw [Law.left,Law.add] at h
  change B.Z x y ≤ (1/2)*(B.Z x x+B.Z y y) at h
  rw [B.Z_self,B.Z_self] at h
  unfold μ at h
  linarith only [ex,ey,h]

theorem Z_mean : C.a.J B.Z = B.ms := by
  unfold Z
  rw [← C.a.through (fun z x y => B.F x z*B.F y z)]
  apply C.a.congr
  intro z
  rw [C.a.expand_sq (fun x => B.F x z)]
  have he := C.a.congr (fun i => B.F_sym i z)
  rw [he,B.mean_F]

theorem diag_eq : B.diagSq = 4+4*B.z+B.ms := by
  have e (x : V) : B.Z x x^2 = 4+4*B.μ x+B.μ x^2 := by rw [B.Z_self]; ring
  have h := C.a.congr e
  rw [Law.add,Law.add,Law.const,Law.left,B.μ_mean] at h
  exact h

end Screen

#print axioms Screen.ms_le
#print axioms Screen.Z_bounds
#print axioms Screen.Z_mean
#print axioms Screen.diag_eq
end Bounds934
