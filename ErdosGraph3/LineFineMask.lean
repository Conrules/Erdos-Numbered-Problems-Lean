import ErdosGraph3.LineCentred

/-!
# Sharper adjustment when the mask has sufficient mass

Retain the exact quadratic term from the mask rather than
discarding it. At the two other squares use asymmetric weights,
favouring the transport error at long times.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

theorem fine_energy (f a : V → ℝ) (ha : ∀ x, a x ^ 2 = a x)
    (supp : ∀ x, f x*a x = f x) (hm : 33/50 ≤ C.a.E a) :
    C.energy f - (31/20)*(C.a.E f)^2 ≤ C.energy (C.adjust f a) := by
  have e (x : V) : C.adjust f a x ^ 2 =
      f x^2-(3*C.a.E f)*f x+((9/4)*(C.a.E f)^2)*a x := by
    have m := congrArg (fun t => C.a.E f * t) (supp x)
    have n := congrArg (fun t => (C.a.E f)^2 * t) (ha x)
    unfold adjust
    linarith only [m,n]
  have h := C.a.congr e
  rw [Law.add,Law.sub,Law.left,Law.left] at h
  have b := mul_le_mul_of_nonneg_left hm (sq_nonneg (C.a.E f))
  unfold energy
  linarith only [h,b,sq_nonneg (C.a.E f)]

theorem fine_penalty (f a : V → ℝ) (ha : ∀ x, a x ^ 2 = a x)
    (supp : ∀ x, f x*a x = f x) (hi : ∀ x, a x ≤ 1)
    (hf : C.energy f ≤ 1) (t : ℝ) :
    t*C.gain f - (1/2)*(C.a.E f)^2 - ((9/2)*t^2)*C.energy (C.maskError a) ≤
      t*C.gain (C.adjust f a) := by
  let b := C.a.E f
  let z := C.maskError a
  let l (x : V) := f x-(3/4)*b*a x
  have he : C.energy l ≤ 1 := (C.small_shift f a ha supp hi).trans hf
  have p (x : V) :
      (3*b*t)*(f x*z x) - ((9/4)*b^2*t)*(a x*z x) ≤
        (b^2/2)*l x^2 + ((9/2)*t^2)*z x^2 := by
    have h := sq_nonneg (b*l x - 3*t*z x)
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

theorem fine_upper (f a : V → ℝ) (hf : C.energy f ≤ 1) (j : ℕ) :
    C.energy (C.go j (C.mix (C.adjust f a))) ≤
      (9/8)*(C.energy (C.go j (C.mix f)) - (9/4)*(C.a.E f)^2) +
      (81/4)*C.energy (C.maskError a) := by
  have hb : C.a.E f ^ 2 ≤ 1 := (C.a.sq f).trans hf
  have e := funext (C.mix_adjust f a)
  have m : C.maskError a = fun x => C.mix a x - 1 := rfl
  have h (x : V) : C.go j (C.mix (C.adjust f a)) x ^ 2 ≤
      (9/8)*(C.go j (C.mix f) x - (3/2)*C.a.E f)^2 +
      (81/4)*C.go j (C.maskError a) x ^ 2 := by
    have s := mul_le_mul_of_nonneg_right hb (sq_nonneg (C.go j (C.maskError a) x))
    have d := sq_nonneg (C.go j (C.mix f) x - (3/2)*C.a.E f +
      12*C.a.E f*C.go j (C.maskError a) x)
    rw [e,C.go_minus,C.go_scale]
    rw [m,C.go_minus,C.go_const] at s d ⊢
    linarith only [s,d]
  have q := C.a.mono h
  rw [Law.add,Law.left,Law.left] at q
  rw [← C.centre_energy]
  exact q.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (C.energy_le (C.maskError a) j) (by norm_num)))

theorem fine_individual (f a : V → ℝ) (ha : ∀ x, a x ^ 2 = a x)
    (supp : ∀ x, f x*a x = f x) (hi : ∀ x, a x ≤ 1)
    (hf : C.energy f ≤ 1) (hm : 33/50 ≤ C.a.E a) (j : ℕ) :
    C.energy f + (4*j+2)*C.gain f - (41/20)*(C.a.E f)^2 -
      ((9/2)*(4*j+2)^2)*C.energy (C.maskError a) ≤
      4^j*((9/8)*(C.energy (C.go j (C.mix f)) - (9/4)*(C.a.E f)^2) +
      (81/4)*C.energy (C.maskError a)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (C.fine_upper f a hf j) (by positivity))
  linarith only [C.fine_energy f a ha supp hm,
    C.fine_penalty f a ha supp hi hf (4*j+2),C.mix_slope j (C.adjust f a)]

end Chain

#print axioms Chain.fine_energy
#print axioms Chain.fine_penalty
#print axioms Chain.fine_upper
#print axioms Chain.fine_individual
end Bounds934
