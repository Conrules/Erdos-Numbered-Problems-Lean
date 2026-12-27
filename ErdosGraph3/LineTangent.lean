import ErdosGraph3.LineMoment

/-!
# A tangent bound retaining the constant component

Taking the variance of Pg - c g gives a lower bound on the
two-step average in terms of the one-step average. The final
square is helpful when the test functions have nonzero mean.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

theorem tangent (g : V → ℝ) (c : ℝ) :
    (2*c)*C.form C.w g - c^2*C.a.E (fun x => g x ^ 2) +
      (1-c)^2*(C.a.E g)^2 ≤ C.form C.K g := by
  let h (x : V) := C.act g x - c*g x
  have mean : C.a.E h = (1-c)*C.a.E g := by
    unfold h act
    rw [Law.sub,Law.left,C.stationary]
    ring
  have eq (x : V) : h x ^ 2 =
      C.act g x ^ 2 - (2*c)*(g x*C.act g x) + c^2*g x ^ 2 := by
    unfold h; ring
  have sq := C.a.sq h
  rw [mean,C.a.congr eq,Law.add,Law.sub,Law.left,Law.left] at sq
  rw [C.form_w,C.form_K]
  linarith only [sq]

end Chain

#print axioms Chain.tangent
end Bounds934
