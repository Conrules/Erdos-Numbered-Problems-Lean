import ErdosGraph3.PackLaw

/-!
# One-sided exponential control

Only upward increments need a uniform bound. For the quadratic term, a
centered loss costs at most the uncentered second moment. This distinction
handles the rare event that the selected point is the centre of a test.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

lemma exp_upper {x : ℝ} (hx : x ≤ 1) : exp x ≤ 1 + x + x^2 := by
  rcases le_total (-1) x with l | l
  · linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨l,hx⟩))).2]
  have h : exp x ≤ 1 := exp_le_one_iff.mpr (by linarith)
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : x ≤ 0) (by linarith : x+1 ≤ 0)]

namespace Law

variable {V : Type*} {B : Finset V} (P : Law B) {f g : V → ℝ}

lemma quadratic {a r : ℝ} (shift : ∀ z ∈ B, f z = a * (r - g z))
    (center : P.avg f = 0) : P.avg (fun z => (f z)^2) ≤ a^2 * P.avg (fun z => (g z)^2) := by
  have co : P.avg (fun z => (f z)^2) =
      P.avg (fun z => a^2 * (g z)^2 + (2*a*r) * f z - (a*r)^2) := by
    apply P.congr
    intro z hz
    rw [shift z hz]
    ring
  rw [co,P.sub,P.add,P.mul,P.mul,center,P.constant]
  linarith [sq_nonneg (a*r)]

lemma exponent {β : ℝ} (small : ∀ z ∈ B, f z ≤ 1) (center : P.avg f = 0)
    (second : P.avg (fun z => (f z)^2) ≤ β) :
    P.avg (fun z => exp (f z)) ≤ exp β := by
  have e : P.avg (fun z => exp (f z)) ≤ P.avg (fun z => 1 + f z + (f z)^2) :=
    P.mono fun z hz => exp_upper (small z hz)
  rw [P.add,P.add,P.constant,center] at e
  linarith only [e,second,Real.add_one_le_exp β]

lemma drift {a b r β : ℝ} (shift : ∀ z ∈ B, f z = r - g z)
    (center : P.avg f = 0) (small : ∀ z ∈ B, a * f z ≤ 1)
    (second : a^2 * P.avg (fun z => (g z)^2) ≤ β) :
    P.avg (fun z => exp (b + a * f z)) ≤ exp b * exp β := by
  have cen : P.avg (fun z => a * f z) = 0 := by rw [P.mul,center,mul_zero]
  have h := P.quadratic (a := a) (r := r) (g := g)
    (fun z hz => congrArg (a * ·) (shift z hz)) cen
  simp_rw [Real.exp_add]
  rw [P.mul]
  exact mul_le_mul_of_nonneg_left (P.exponent small cen (h.trans second)) (exp_pos _).le

end Law

#print axioms exp_upper
#print axioms Law.drift
end Bounds567.Packing
