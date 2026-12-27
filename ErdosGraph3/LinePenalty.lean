import ErdosGraph3.LineMask

/-!
# The cost of adjusting the test function

The function f minus three quarters of its mean times the mask
has no more energy than f. Completing a square then controls the
cross term in the gain, uniformly in the number of steps.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

theorem small_shift (f a : V → ℝ) (ha : ∀ x, a x ^ 2 = a x)
    (supp : ∀ x, f x*a x = f x) (hi : ∀ x, a x ≤ 1) :
    C.energy (fun x => f x-(3/4)*C.a.E f*a x) ≤ C.energy f := by
  have e (x : V) : (f x-(3/4)*C.a.E f*a x)^2 ≤
      f x^2 - ((3/2)*C.a.E f)*f x + (9/16)*(C.a.E f)^2 := by
    have m := mul_le_mul_of_nonneg_left ((ha x).le.trans (hi x)) (sq_nonneg (C.a.E f))
    have t := congrArg (fun z => C.a.E f*z) (supp x)
    linarith only [m,t]
  have h := C.a.mono e
  rw [Law.add,Law.sub,Law.left,Law.const] at h
  unfold energy
  linarith only [h,sq_nonneg (C.a.E f)]

theorem gain_penalty (f a : V → ℝ) (ha : ∀ x, a x ^ 2 = a x)
    (supp : ∀ x, f x*a x = f x) (hi : ∀ x, a x ≤ 1)
    (hf : C.energy f ≤ 1) (t : ℝ) :
    t*C.gain f - (C.a.E f)^2 - ((9/4)*t^2)*C.energy (C.maskError a) ≤
      t*C.gain (C.adjust f a) := by
  let b := C.a.E f
  let z := C.maskError a
  let l (x : V) := f x-(3/4)*b*a x
  have he : C.energy l ≤ 1 := (C.small_shift f a ha supp hi).trans hf
  have p (x : V) :
      (3*b*t)*(f x*z x) - ((9/4)*b^2*t)*(a x*z x) ≤
        b^2*l x^2 + ((9/4)*t^2)*z x^2 := by
    have h := sq_nonneg (b*l x - (3/2)*t*z x)
    unfold l at h ⊢
    linarith only [h]
  have h := C.a.mono p
  rw [Law.sub,Law.add,Law.left,Law.left,Law.left,Law.left] at h
  have m := mul_le_mul_of_nonneg_left he (sq_nonneg b)
  rw [C.gain_adjust f a ha supp]
  unfold energy at m ⊢
  unfold dot
  unfold z b at h
  unfold b at m
  linarith only [h,m]

theorem adjusted_lower (f a : V → ℝ) (ha : ∀ x, a x ^ 2 = a x)
    (supp : ∀ x, f x*a x = f x) (hi : ∀ x, a x ≤ 1)
    (hf : C.energy f ≤ 1) (j : ℕ) :
    C.energy f + (4*j+2)*C.gain f - 4*(C.a.E f)^2 -
      ((9/4)*(4*j+2)^2)*C.energy (C.maskError a) ≤
      4^j*C.energy (C.go j (C.mix (C.adjust f a))) := by
  linarith only [C.energy_adjust f a supp,
    C.gain_penalty f a ha supp hi hf (4*j+2),C.mix_slope j (C.adjust f a)]

end Chain

#print axioms Chain.small_shift
#print axioms Chain.gain_penalty
#print axioms Chain.adjusted_lower
end Bounds934
