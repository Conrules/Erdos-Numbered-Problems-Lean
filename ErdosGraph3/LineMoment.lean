import ErdosGraph3.LineScreen

/-!
# A two-step moment inequality without a spectral expansion

For a test function g take the variance of Pg - g/4. This
keeps the contribution of the constant function and gives
the tangent inequality for the second moment directly.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

namespace Law

theorem through (a : Law V) (f : V → V → V → ℝ) :
    a.E (fun x => a.J (f x)) = a.J (fun y z => a.E (fun x => f x y z)) := by
  unfold J
  rw [a.commute a]
  exact a.congr fun y => a.commute a (fun x z => f x y z)

theorem flip4 (a : Law V) (f : V → V → V → V → ℝ) :
    a.J (fun x y => a.J (f x y)) =
      a.J (fun z u => a.J (fun x y => f x y z u)) := by
  change a.E (fun x => a.E (fun y => a.J (f x y))) = _
  simp_rw [a.through]
  rfl

theorem expand_sq (a : Law V) (f : V → ℝ) :
    a.J (fun x y => f x * f y) = (a.E f)^2 := by
  simp only [J,left,right,pow_two]

end Law

namespace Chain
variable (C : Chain V)

def act (g : V → ℝ) (x : V) := (C.step x).E g

def form (H : V → V → ℝ) (g : V → ℝ) := C.a.J (fun x y => H x y * (g x*g y))

theorem form_K (g : V → ℝ) :
    C.form C.K g = C.a.E (fun x => C.act g x ^ 2) := by
  have h := C.self_adj g (fun z => (C.step z).E g)
  simp only [C.twice] at h
  rw [form,Law.J]
  simp only [act,pow_two]
  rw [← h]
  apply C.a.congr
  intro x
  rw [← Law.left]
  exact C.a.congr fun y => mul_left_comm _ _ _

theorem form_w (g : V → ℝ) :
    C.form C.w g = C.a.E (fun x => g x*C.act g x) := by
  unfold form Law.J act
  apply C.a.congr
  intro x
  rw [C.step_E,← Law.left]
  exact C.a.congr fun y => mul_left_comm _ _ _

theorem positive (g : V → ℝ) :
    (1/2)*C.form C.w g - (1/16)*C.a.E (fun x => (g x)^2) +
      (9/16)*(C.a.E g)^2 ≤ C.form C.K g := by
  let h (x : V) := C.act g x - (1/4)*g x
  have mean : C.a.E h = (3/4)*C.a.E g := by
    unfold h act
    rw [Law.sub,Law.left,C.stationary]
    ring
  have e (x : V) : (h x)^2 =
      C.act g x ^2 - (1/2)*(g x*C.act g x) + (1/16)*(g x)^2 := by
    unfold h; ring
  have sq := C.a.sq h
  rw [mean,C.a.congr e,Law.add,Law.sub,Law.left,Law.left] at sq
  rw [C.form_w,C.form_K]
  linarith only [sq]

end Chain

#print axioms Law.flip4
#print axioms Chain.form_K
#print axioms Chain.positive
end Bounds934
