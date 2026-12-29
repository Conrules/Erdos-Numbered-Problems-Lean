import ErdosGraph3.ThetaPathPattern

/-!
# An arithmetic inequality for the degree weights

Multiply the three-term AM–GM inequality by a nonnegative
factor to retain the degree second moment. The two correction
terms cost the same amount at every non-isolated vertex.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {x y r c : ℝ}

lemma triple (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) :
    3*r^2 ≤ x*y + r^3*(x⁻¹+y⁻¹) := by
  let z := Real.sqrt (x*y)
  have q : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have e : z^2 = x*y := Real.sq_sqrt (by positivity)
  have s : 2*z ≤ x+y := by
    nlinarith [sq_nonneg (x-y)]
  rw [← mul_le_mul_iff_right₀ (mul_pos hx hy)]
  have eq : (x*y)*(x*y + r^3*(x⁻¹+y⁻¹)) = (x*y)^2+r^3*(x+y) := by
    field_simp
    ring
  rw [eq,← e]
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (z-r)) q.le)
    (show 0 ≤ z+2*r by positivity),mul_le_mul_of_nonneg_left s (pow_nonneg hr 3)]

def toll (c r x : ℝ) := (2*r^3+3*c*r^2)*x⁻¹

lemma charge_of_factor (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c)
    (l : 0 ≤ 2 - c*(x⁻¹+y⁻¹)) (hr : 0 ≤ r) :
    6*r^2 + c*(x+y) ≤ 2*x*y + toll c r x + toll c r y := by
  have e : c*(x⁻¹+y⁻¹)*(x*y) = c*(x+y) := by field_simp; ring
  unfold toll
  nlinarith only [mul_le_mul_of_nonneg_left (triple hx hy hr) l,e,
    show 0 ≤ c*r^3*(x⁻¹+y⁻¹)^2 by positivity]

lemma charge (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (h : c ≤ 2*x) (k : c ≤ 2*y) (hr : 0 ≤ r) (w : c ≤ 2*r) :
    6*r^2 + c*(x+y) ≤ 2*x*y + toll c r x + toll c r y := by
  by_cases l : 0 ≤ 2 - c*(x⁻¹+y⁻¹)
  · exact charge_of_factor hx hy hc.le l hr
  have a : 2 ≤ c*(x⁻¹+y⁻¹) := by linarith
  have b : 2 ≤ 2*r*(x⁻¹+y⁻¹) := a.trans (mul_le_mul_of_nonneg_right w (by positivity))
  have d : c^2 ≤ 4*r^2 := by nlinarith
  unfold toll
  nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg r),
    mul_le_mul_of_nonneg_left b (sq_nonneg r),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k),d]

#print axioms triple
#print axioms charge
end Bounds766.Theta
