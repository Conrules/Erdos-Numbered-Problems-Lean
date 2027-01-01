import ErdosGraph3.TrianglePotentialConvex

/-!
# Two degree comparisons

The first comparison linearizes a degree drop at its upper
endpoint. In the second, exchanging the two linear factors
can only increase their sum against the two slopes.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

lemma left_slope (p : 1 ≤ a) (q : a ≤ b) : slope b ≤ slope a := by
  induction b, q using Nat.le_induction with
  | base => exact le_rfl
  | succ b t ih => exact (convex (p.trans t)).trans ih

theorem tangent (t : a ≤ b) : f b + ((b:ℝ)-a) * slope b ≤ f a := by
  induction b, t using Nat.le_induction with
  | base => simp
  | succ b t ih =>
    have z : ((b:ℝ)-a) * slope (b+1) ≤ ((b:ℝ)-a)*slope b := by
      rcases Nat.eq_zero_or_pos b with i|i
      · have q : a = 0 := by omega
        simp [i,q]
      exact mul_le_mul_of_nonneg_left (convex i) (sub_nonneg.mpr (by exact_mod_cast t))
    have j : slope (b+1) = f b - f (b+1) := by rw [slope,Nat.add_sub_cancel]
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih,z,j]

lemma exchange (p : 1 ≤ a) (q : 1 ≤ b) :
    ((a:ℝ)-1) * slope a + ((b:ℝ)-1)*slope b ≤
    ((b:ℝ)-1) * slope a + ((a:ℝ)-1)*slope b := by
  rcases le_total a b with t|t
  · have m : (a:ℝ) ≤ b := by exact_mod_cast t
    linarith only [mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr (left_slope p t))]
  have m : (b:ℝ) ≤ a := by exact_mod_cast t
  linarith only [mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr (left_slope q t))]

#print axioms left_slope
#print axioms tangent
#print axioms exchange
end Bounds544.Shearer
