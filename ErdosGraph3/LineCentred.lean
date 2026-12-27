import ErdosGraph3.LinePenalty

/-!
# Controlling the adjusted walk by a variance

After applying P + I/2 the mask is nearly constant. This makes
the energy of the adjusted functions at long times comparable
to the variance of the original functions at the same times.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

theorem mix_mean (f : V → ℝ) : C.a.E (C.mix f) = (3/2)*C.a.E f := by
  change C.a.E (fun x => (C.step x).E f+(1/2)*f x) = _
  rw [Law.add,C.stationary,Law.left]
  ring

theorem mix_adjust (f a : V → ℝ) (x : V) :
    C.mix (C.adjust f a) x = C.mix f x - ((3/2)*C.a.E f)*C.mix a x := by
  have h : C.act (C.adjust f a) x = C.act f x - ((3/2)*C.a.E f)*C.act a x := by
    change (C.step x).E (fun y => f y-(3/2)*C.a.E f*a y) = _
    rw [Law.sub,Law.left]
    rfl
  rw [mix,h,mix,mix,adjust]
  ring

theorem centre_energy (f : V → ℝ) (j : ℕ) :
    C.energy (fun x => C.go j (C.mix f) x - (3/2)*C.a.E f) =
    C.energy (C.go j (C.mix f)) - (9/4)*(C.a.E f)^2 := by
  let b := C.a.E f
  have e (x : V) : (C.go j (C.mix f) x - (3/2)*b)^2 =
      C.go j (C.mix f) x ^ 2 - (3*b)*C.go j (C.mix f) x+(9/4)*b^2 := by ring
  have h := C.a.congr e
  rw [Law.add,Law.sub,Law.left,Law.const,C.go_mean,C.mix_mean] at h
  unfold b at h
  unfold energy
  linarith only [h]

theorem adjusted_upper (f a : V → ℝ) (hf : C.energy f ≤ 1) (j : ℕ) :
    C.energy (C.go j (C.mix (C.adjust f a))) ≤
      2*(C.energy (C.go j (C.mix f)) - (9/4)*(C.a.E f)^2) +
      (9/2)*C.energy (C.maskError a) := by
  have hb : C.a.E f ^ 2 ≤ 1 := (C.a.sq f).trans hf
  have e := funext (C.mix_adjust f a)
  have m : C.maskError a = fun x => C.mix a x - 1 := rfl
  have h (x : V) : C.go j (C.mix (C.adjust f a)) x ^ 2 ≤
      2*(C.go j (C.mix f) x - (3/2)*C.a.E f)^2 +
      (9/2)*C.go j (C.maskError a) x ^ 2 := by
    have s := mul_le_mul_of_nonneg_right hb (sq_nonneg (C.go j (C.maskError a) x))
    have d := sq_nonneg (C.go j (C.mix f) x - (3/2)*C.a.E f +
      (3/2)*C.a.E f*C.go j (C.maskError a) x)
    rw [e,C.go_minus,C.go_scale]
    rw [m,C.go_minus,C.go_const] at s d ⊢
    linarith only [s,d]
  have q := C.a.mono h
  rw [Law.add,Law.left,Law.left] at q
  rw [← C.centre_energy]
  exact q.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (C.energy_le (C.maskError a) j) (by norm_num)))

end Chain

#print axioms Chain.mix_mean
#print axioms Chain.centre_energy
#print axioms Chain.adjusted_upper
end Bounds934
