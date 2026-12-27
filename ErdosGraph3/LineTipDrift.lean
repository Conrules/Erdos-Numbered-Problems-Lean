import ErdosGraph3.LineNoise
import ErdosGraph3.LineBias

/-!
# Recovering the tip disagreement from the walk

On the support the two-step average of S is one half plus
one third of the sum of the noise and the supported remainder.
The density-to-support correction takes values between minus
and plus the sum of the two row deficits.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} (B : Screen C r)

def excess (u v : V) := C.a.E fun y => B.D u y * B.S v y

theorem excess_range (u v : V) : 0 ≤ B.excess u v ∧ B.excess u v ≤ B.loss u := by
  exact ⟨C.a.nnE fun y => mul_nonneg (B.D_lo u y) (B.lo v y),
    C.a.mono fun y => mul_le_of_le_one_right (B.D_lo u y) (B.hi v y)⟩

theorem drift_eq {W : Density C} (B : Screen C r W) (u v : V) :
    B.drift u v = B.loss u+B.loss v-r+2*B.overlap u v := by
  unfold drift
  change r-C.a.E (fun y => B.S u y+B.S v y-2*(B.S u y*B.S v y)) = _
  rw [Law.sub,Law.add,Law.left,B.loss_eq,B.loss_eq]
  unfold overlap size
  ring

theorem support_average {u v : V} (h : B.S u v = 1) :
    C.a.E (fun y => C.K u y * B.S v y) = 1/2+(B.noise u v+B.rest u v)/3 := by
  rw [← C.twice u (B.S v),← B.step_err]
  have hf (z : V) : (C.step z).E (B.S v) = B.L z v :=
    (C.step z).congr fun y => B.sym v y
  simp_rw [hf]
  have eq (z : V) : B.err z v = 3*B.L z v - 3/2 + (3/2)*B.S z v := by
    rw [err]; ring
  have a := (C.step u).congr eq
  rw [Law.add,Law.sub,Law.left,Law.const,Law.left] at a
  change C.move B.err u v =
    3*(C.step u).E (fun z => B.L z v) - 3/2 + (3/2)*B.L u v at a
  linarith only [a,eq u,h]

theorem on_tips {u v : V} (h : B.S u v = 1) :
    B.drift u v = (2*r/3)*B.noise u v +
      (B.loss u+B.loss v-2*B.excess u v) + (2*r/3)*B.rest u v := by
  have e (y : V) : B.S u y*B.S v y =
      r*(C.K u y*B.S v y) - B.D u y*B.S v y := by
    rw [D,show C.square.K = C.K from rfl]
    ring
  have m := C.a.congr e
  rw [Law.sub,Law.left,B.support_average h] at m
  change B.overlap u v = r*(1/2+(B.noise u v+B.rest u v)/3) - B.excess u v at m
  rw [B.drift_eq,m]
  ring

theorem excess_square (u v : V) :
    (B.loss u+B.loss v-2*B.excess u v)^2 ≤
      2*(B.loss u ^ 2 + B.loss v ^ 2) := by
  obtain ⟨a,b⟩ := B.excess_range u v
  have c := mul_le_mul_of_nonneg_right b a
  have d := mul_nonneg (B.loss_lo v) a
  linarith only [c,d,sq_nonneg (B.loss u-B.loss v)]

end Screen

#print axioms Screen.drift_eq
#print axioms Screen.support_average
#print axioms Screen.on_tips
#print axioms Screen.excess_square
end Bounds934
