import ErdosGraph3.CubeFibresConstants

/-!
# Controlling the rounding loss

The main term is stationary at the chosen proportion.
The tangent bound for the square root makes the loss
quadratic in the error of rounding to an even integer.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

open Real
variable {r s x y a b d t R P N E : ℝ}

lemma identity (r : ℝ) :
    beta*(2+r)*(4+r+alpha) =
      4+4*r-r^2 + (beta+1)*(alpha-r)^2 := by
  unfold beta
  linear_combination (1-alpha+3*r)/9*equation

lemma tangent (h : 0 ≤ r) :
    2*lead*(2+r)*√(2+r) ≤ 4+4*r-r^2 + 2*(alpha-r)^2 := by
  have z := alpha_range.1
  have t : 2*√(2+alpha)*√(2+r) ≤ 4+r+alpha := by
    linarith only [sq_nonneg (√(2+alpha)-√(2+r)),sq_sqrt (by positivity : 0 ≤ 2+alpha),
      sq_sqrt (by positivity : 0 ≤ 2+r)]
  have g := mul_le_mul_of_nonneg_left t
    (show 0 ≤ beta*(2+r) by have := beta_range.1; positivity)
  rw [identity] at g
  unfold lead
  linarith only [g,mul_le_mul_of_nonneg_right beta_range.2.le (sq_nonneg (alpha-r))]

lemma next_pos : 0 < nextTerm := by linarith [next_lower]

lemma correction (h : 0 ≤ r) (e : r ≤ alpha) :
    2*nextTerm*(2+r)*√(√(2+r)) ≤ r*(1-r)+(alpha-r) := by
  have t : nextTerm*(2+r)*√(√(2+r)) ≤ nextTerm*(2+alpha)*√(√(2+alpha)) := by
    have u := next_pos
    have v := alpha_range.1
    gcongr
  rw [next_eval] at t
  linarith only [t,pow_le_pow_left₀ h e 2]

lemma rounded_main (h : 0 ≤ r) (p : 1 ≤ P) (lo : r ≤ alpha)
    (hi : (alpha-r)*P ≤ 2) :
    2*lead*(2+r)*√(2+r)*P^6 ≤ (4+4*r-r^2)*P^6 + 8*P^4 := by
  have z : 0 ≤ P := by linarith
  have g := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr lo) z) hi 2
  linarith only [mul_le_mul_of_nonneg_right (tangent h) (pow_nonneg z 6),
    mul_le_mul_of_nonneg_right g (pow_nonneg z 4)]

lemma rounded_next (h : 0 ≤ r) (p : 1 ≤ P) (lo : r ≤ alpha)
    (hi : (alpha-r)*P ≤ 2) :
    2*nextTerm*(2+r)*√(√(2+r))*P^5 ≤ r*(1-r)*P^5 + 2*P^4 := by
  have z : 0 ≤ P := by linarith
  linarith only [mul_le_mul_of_nonneg_right (correction h lo) (pow_nonneg z 5),
    mul_le_mul_of_nonneg_right hi (pow_nonneg z 4)]

#print axioms identity
#print axioms tangent
#print axioms correction
#print axioms rounded_main
#print axioms rounded_next
end Bounds576
