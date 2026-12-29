import ErdosGraph3.CubeSecantBridge

/-!
# An explicit interpolation error near density one half

For neighboring knots the difference is twice their product
divided by s. A weighted distance estimate makes the penalty
at most x³/(2s³) before multiplication by the curvature.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Secant

open Bounds86.Chroma Bounds86.Shape Bounds86.Mosaic

variable {h n r : ℕ} {s x y z a b u v : ℝ}

theorem distance_bound (hs : 0 < s) (p : 0 < y) (t : y < z)
    (d : s*(z-y) = 2*z*y) :
    (x-y)*(z-x)*s^2 ≤ x^2*y*z := by
  have h := congrArg (fun c => x^2*c^2) d
  have j := mul_nonneg (sq_nonneg (x*(z+y)-2*y*z)) (pow_pos hs 2).le
  have k : 0 ≤ (x^2*y*z - (x-y)*(z-x)*s^2)*(4*y*z) := by
    linarith only [j,h]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left k
    (by have := p.trans t; positivity))

theorem penalty (hs : 0 < s) (p : 0 < y) (t : y < z)
    (d : s*(z-y) = 2*z*y) (l : y ≤ x) (u : 2*s*z ≤ 1) :
    (x-y)*(z-x) ≤ x^3/(2*s^3) := by
  have e := distance_bound (x := x) hs p t d
  have a := mul_le_mul_of_nonneg_left u (show 0 ≤ x^2*y by positivity)
  have b := mul_le_mul_of_nonneg_left l (sq_nonneg x)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ 2*s by positivity),a,b]

theorem interpolation (hs : s = 2^r) (p : 1 ≤ s) (hh : h+1 ≤ 4^r)
    (l : knot s (s^2+h+1) ≤ x) (u : x ≤ knot s (s^2+h)) :
    profile (1/2+x) ≤ curve s x + (2+3/s)*x^3/(2*s^3) := by
  have sp : 0 < s := by linarith
  have a : 0 < s^2+h := by positivity
  have z : 2*s*knot s (s^2+h) ≤ 1 := by
    rw [knot,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) h]
  have b : 0 < knot s (s^2+h+1) := by unfold knot; positivity
  obtain ⟨t,d⟩ := separate sp a
  have e : knot s (s^2+h) ≤ 1/2 := by
    linarith only [z,mul_le_mul_of_nonneg_right p (b.trans t).le]
  have y := upper hs hh
  rw [Nat.cast_add,Nat.cast_one,← add_assoc] at y
  apply (chord l u e y (upper hs (show h ≤ 4^r by omega))).trans
  rw [mul_assoc (2+3/s),mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (penalty sp b t d l z) (by positivity))

end Secant

#print axioms Secant.distance_bound
#print axioms Secant.penalty
#print axioms Secant.interpolation
end Bounds86
