import ErdosGraph3.CubeSecantKnots

/-!
# A chord across two neighboring examples

The limiting square density is convex. At a point between
two examples on the same quadratic, the interpolation
penalty is the leading coefficient times the product of
the distances from the two endpoints.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Secant

open Bounds86.Chroma Bounds86.Shape Bounds86.Mosaic

variable {h n r : ℕ} {s x y z a b u v : ℝ}

theorem chord (l : y ≤ x) (u : x ≤ z) (p : z ≤ 1/2)
    (e : profile (1/2+y) ≤ curve s y) (f : profile (1/2+z) ≤ curve s z) :
    profile (1/2+x) ≤ curve s x + (2+3/s)*(x-y)*(z-x) := by
  rcases (l.trans u).eq_or_lt with t|t
  · have v := l.antisymm (u.trans t.ge)
    simpa only [← v,sub_self,mul_zero,zero_mul,add_zero] using e
  let a := (z-x)/(z-y)
  let b := (x-y)/(z-y)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr t.le)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t.le)
  have h : 0 < z-y := sub_pos.mpr t
  have w : a+b = 1 := by unfold a b; field_simp; ring
  have d : a*(1/2+y)+b*(1/2+z) = 1/2+x := by unfold a b; field_simp; ring
  have m := sub_nonpos.mp (no_deviation (p := 1/2+y) (q := 1/2+z)
    (by linarith only [t,p]) (by linarith only [p]) ha hb w)
  rw [d] at m
  refine (m.trans (add_le_add (mul_le_mul_of_nonneg_left e ha)
    (mul_le_mul_of_nonneg_left f hb))).trans_eq ?_
  unfold a b curve
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff h.ne']
  ring

theorem cubic_gap (p : 0 ≤ x) (s : ℝ) :
    curve s x ≤ 2*x^2 + (9/2)*x^3 := by
  by_cases e : s = 0
  · simp [curve,e]
    positivity
  have a : 2*x^2 + (9/2)*x^3 - curve s x = x*(3*x-1/s)^2/2 := by
    unfold curve
    field_simp
    ring
  rw [← sub_nonneg,a]
  positivity

theorem separate (p : 0 < s) (l : 0 < a) :
    knot s (a+1) < knot s a ∧
    s*(knot s a - knot s (a+1)) = 2*knot s a * knot s (a+1) := by
  unfold knot
  constructor
  · exact div_lt_div_of_pos_left p (by positivity) (by linarith)
  field_simp
  ring

end Secant

#print axioms Secant.chord
#print axioms Secant.cubic_gap
#print axioms Secant.separate
end Bounds86
