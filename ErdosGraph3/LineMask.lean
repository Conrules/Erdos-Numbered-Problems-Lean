import ErdosGraph3.LineMixed

/-!
# Subtracting a multiple of a support mask

If f is zero outside a mask a, subtract 3/2 times its mean
times a. A mask of mass 2/3 would centre it exactly. The gain
after subtraction is controlled by the error of (P + I/2)a
from the constant one.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

def adjust (f a : V → ℝ) (x : V) := f x - (3/2)*C.a.E f*a x
def maskError (a : V → ℝ) (x : V) := C.mix a x - 1

theorem energy_adjust (f a : V → ℝ) (supp : ∀ x, f x*a x = f x) :
    C.energy f - 3*(C.a.E f)^2 ≤ C.energy (C.adjust f a) := by
  have h (x : V) : f x^2 - (3*C.a.E f)*f x ≤ C.adjust f a x ^ 2 := by
    have he := congrArg (fun z => (3*C.a.E f)*z) (supp x)
    unfold adjust
    linarith only [he,sq_nonneg ((3/2)*C.a.E f*a x)]
  have m := C.a.mono h
  rw [Law.sub,Law.left] at m
  unfold energy
  linarith only [m]

theorem mask_cross (f a : V → ℝ) (supp : ∀ x, f x*a x = f x) :
    C.dot a (C.act f) - (1/2)*C.dot a f = C.dot f (C.maskError a) := by
  rw [C.reverse,C.swap (C.act a),C.swap a]
  unfold dot
  rw [← Law.left,← Law.sub]
  apply C.a.congr
  intro x
  unfold maskError mix
  linarith only [supp x]

theorem gain_mask (a : V → ℝ) (ha : ∀ x, a x ^ 2 = a x) :
    C.gain a = C.dot a (C.maskError a) := by
  rw [gain,ray,← C.dot_self]
  exact C.mask_cross a a fun x => by rw [← pow_two,ha]

theorem gain_scaled (a : V → ℝ) (r : ℝ) :
    C.gain (fun x => r*a x) = r^2 * C.gain a := by
  unfold gain ray energy dot
  have e (x : V) : C.act (fun y => r*a y) x = r*C.act a x := (C.step x).left _ _
  simp_rw [e]
  rw [← Law.left,← Law.sub,← Law.left,← Law.sub,← Law.left]
  exact C.a.congr fun _ => by ring

theorem gain_adjust (f a : V → ℝ) (ha : ∀ x, a x ^ 2 = a x)
    (supp : ∀ x, f x*a x = f x) :
    C.gain (C.adjust f a) = C.gain f -
      3*C.a.E f * C.dot f (C.maskError a) +
      (9/4)*(C.a.E f)^2 * C.dot a (C.maskError a) := by
  let b := -(3/2)*C.a.E f
  have e : C.adjust f a = fun x => f x+b*a x := funext fun x => by
    unfold adjust b; ring
  rw [e,C.gain_perturb,C.gain_scaled,C.gain_mask a ha,
    C.swap _ (C.act f),C.dot_left,C.swap (C.act f),
    C.swap _ f,C.dot_left,C.swap f a,← C.mask_cross f a supp]
  unfold b
  ring

end Chain

#print axioms Chain.energy_adjust
#print axioms Chain.mask_cross
#print axioms Chain.gain_scaled
#print axioms Chain.gain_adjust
end Bounds934
