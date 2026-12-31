import ErdosGraph3.CubeFibresComparison

/-!
# Two supporting lines and a rounding estimate in the reverse direction

The polynomial for the first term has a gap at least
(r−α)² from its upper envelope. For the second term a
linear error remains, whose slope is less than 1/4.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

open Real
variable {r s x y a b d t R P N E : ℝ}

lemma convex_three (u : 0 ≤ x) (v : 0 ≤ y) :
    3*x*y ≤ 2*√x*y*√y + x^2 := by
  have a := mul_nonneg (sqrt_nonneg x) (mul_nonneg (sq_nonneg (√y-√x))
    (show 0 ≤ 2*√y+√x by positivity))
  have b : 3*(√x)^2*(√y)^2 ≤ 2*√x*(√y)^2*√y + ((√x)^2)^2 := by
    linarith only [a]
  rwa [sq_sqrt u,sq_sqrt v] at b

lemma convex_five (u : 0 ≤ x) (v : 0 ≤ y) :
    5*√(√x)*y ≤ 4*y*√(√y) + x*√(√x) := by
  let a := √(√x)
  let b := √(√y)
  have t : a^4 = x := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,show a^2 = √x from sq_sqrt (sqrt_nonneg _),
      sq_sqrt u]
  have w : b^4 = y := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,show b^2 = √y from sq_sqrt (sqrt_nonneg _),
      sq_sqrt v]
  have z : 0 ≤ a := sqrt_nonneg _
  have h : 0 ≤ b := sqrt_nonneg _
  have p : 0 ≤ 4*b^3+3*a*b^2+2*a^2*b+a^3 := by positivity
  change 5*a*y ≤ 4*y*b + x*a
  rw [← w,← t]
  linarith only [mul_nonneg (sq_nonneg (b-a)) p]

lemma main_envelope (h : 0 ≤ r) :
    4+4*r-r^2 + (r-alpha)^2 ≤ 2*lead*(2+r)*√(2+r) := by
  have b := alpha_range.1
  have u := mul_le_mul_of_nonneg_left (convex_three (x := 2+alpha) (y := 2+r)
    (by positivity) (by positivity)) beta_range.1.le
  rw [lead]
  linarith only [u,identity r]

def slope : ℝ := 1-2*alpha-5/2*nextTerm*√(√(2+alpha))

lemma slope_range : 0 ≤ slope ∧ slope ≤ 1/4 := by
  have a := alpha_bounds.1
  have b := alpha_bounds.2
  have p : 0 < 2+alpha := by linarith
  have h : slope*(2+alpha) = 2-17/4*alpha-3/4*alpha^2 := by
    unfold slope
    linarith only [next_eval]
  constructor <;> apply le_of_mul_le_mul_right _ p <;> nlinarith

lemma second_envelope (h : 0 ≤ r) :
    r*(1-r) ≤ 2*nextTerm*(2+r)*√(√(2+r)) + slope*(r-alpha) := by
  have b := alpha_range.1
  have u := mul_le_mul_of_nonneg_left (convex_five (x := 2+alpha) (y := 2+r)
    (by positivity) (by positivity)) next_pos.le
  unfold slope
  linarith only [u,next_eval,sq_nonneg (r-alpha)]

#print axioms convex_three
#print axioms convex_five
#print axioms main_envelope
#print axioms slope_range
#print axioms second_envelope
end Bounds576
