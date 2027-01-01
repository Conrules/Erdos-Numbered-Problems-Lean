import ErdosGraph3.BookDegreeBounds

/-!
# Convexity including the change of recurrence

At degrees through r the weights agree with the reciprocal
degree-plus-one bound. After that range use the rational
lower bound to compare the two successive slope formulas.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

lemma early (a : 1 ≤ d) (b : d ≤ r) : slope r (d+1) ≤ slope r d := by
  have s := initial ((Nat.sub_le d 1).trans b)
  rw [Nat.cast_sub a,Nat.cast_one,sub_add_cancel] at s
  have t : (d:ℝ) * slope r d = f r d := by
    unfold slope
    linarith only [s,initial b]
  have w := slope_step r d
  have v : (d:ℝ) ≤ den r (d+1) := by
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (excess_nonneg _ _)))
    push_cast
    linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  refine (mul_le_mul_of_nonneg_right v (slope_nonneg _ _)).trans ?_
  linarith only [initial b,t,w]

lemma sharper (h : r ≤ d) :
    3*(d:ℝ)+3-r ≤ (2*(d:ℝ)^2+6*d+3-r)*f r d := by
  apply le_of_mul_le_mul_left _ (show 0 < (d+r+2:ℝ) by positivity)
  have t := sub_nonneg.mpr (show (r:ℝ) ≤ d by exact_mod_cast h)
  have a := mul_nonneg t (show 0 ≤ (d:ℝ)-r+3 by linarith only [t])
  have s := mul_le_mul_of_nonneg_left (floor r d)
    (show 0 ≤ 2*(d:ℝ)^2+6*d+3-r by
      linarith only [t,sq_nonneg (d:ℝ),Nat.cast_nonneg (α := ℝ) d])
  linarith only [s,a]

theorem convex (a : 1 ≤ d) (r : ℕ) : slope r (d+1) ≤ slope r d := by
  rcases le_or_gt d r with p|p
  · exact early a p
  have u : 0 < (d:ℝ)-r := sub_pos.mpr (by exact_mod_cast p)
  have h := balance r d
  rw [excess_eq p.le] at h
  apply le_of_mul_le_mul_left _
    (show 0 < d*((d:ℝ)-r)*den r (d+1) from mul_pos (by positivity) (den_pos _ _))
  have s := congrArg (fun w : ℝ => den r (d+1)*w) h
  have t := congrArg (fun w : ℝ => d*((d:ℝ)-r)*w) (slope_step r d)
  simp only [den,excess_eq (show r ≤ d+1 by omega),Nat.cast_add,Nat.cast_one] at s t ⊢
  linarith only [s,t,sharper p.le]

#print axioms early
#print axioms sharper
#print axioms convex
end Bounds159.Weight
