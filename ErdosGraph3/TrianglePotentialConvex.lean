import ErdosGraph3.TrianglePotentialBase

/-!
# Convexity on the integers

Successive drops in the degree weight are positive or
zero and decrease with the degree. The endpoint zero
itself does not require a left difference.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

lemma slope_step (n : ℕ) :
    ((n+1:ℝ)^2+1)*slope (n+1) = (n+2:ℝ)*f n - 1 := by
  have a := step (n+1)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Nat.add_sub_cancel] at a
  rw [slope,Nat.add_sub_cancel]
  linarith only [a]

lemma slope_nonneg (n : ℕ) : 0 ≤ slope n := by
  cases n with
  | zero => simp [slope]
  | succ n =>
    apply nonneg_of_mul_nonneg_right _ (show 0 < (n+1:ℝ)^2+1 by positivity)
    rw [slope_step]
    linarith only [floor n,mul_nonneg (show 0 ≤ (n+1:ℝ) by positivity) (positive n).le]

lemma decreasing : Antitone f := by
  apply antitone_nat_of_succ_le
  intro n
  simpa [slope] using slope_nonneg (n+1)

lemma rational (p : 1 ≤ d) :
    3*(d:ℝ)+2 ≤ (2*(d:ℝ)^2+6*d+2) * f d := by
  apply le_of_mul_le_mul_left _ (show 0 < (d+3:ℝ) by positivity)
  have t := mul_nonneg (sub_nonneg.mpr (show (1:ℝ) ≤ d by exact_mod_cast p))
    (show 0 ≤ (d+2:ℝ) by positivity)
  linear_combination (2*(d:ℝ)^2+6*d+2)*(floor d) + t

lemma convex (p : 1 ≤ d) : slope (d+1) ≤ slope d := by
  rcases p.eq_or_lt with e|t
  · subst d;norm_num [slope,f]
  have b : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast t)
  apply le_of_mul_le_mul_left _
    (show 0 < d*((d:ℝ)-1)*((d+1:ℝ)^2+1) by positivity)
  linear_combination ((d+1:ℝ)^2+1)*(balance d) + d*((d:ℝ)-1)*(slope_step d) + rational p

#print axioms slope_step
#print axioms slope_nonneg
#print axioms decreasing
#print axioms rational
#print axioms convex
end Bounds544.Shearer
