import ErdosGraph3.TrianglePotentialIndependence
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Logarithmic comparison for consecutive weights

The first differences of (d−1) f(d) dominate 1/(d+2).
This fits a shifted logarithm with an elementary error bound.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

lemma increment (n : ℕ) :
    ((n:ℝ)-1)*f n + 1/(n+2:ℝ) ≤ n*f (n+1) := by
  have a := step (n+1)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Nat.add_sub_cancel] at a
  have b : 1 ≤ (n+2:ℝ)*f n := by
    linarith only [floor n,mul_nonneg (show 0 ≤ (n+1:ℝ) by positivity) (positive n).le]
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < ((n+1:ℝ)^2+1) by positivity)
  linear_combination -(n:ℝ)*(n+2)*a + 2*b

lemma log_increment (n : ℕ) :
    log (n+1+2:ℝ) - log (n+2:ℝ) ≤ 1/(n+2:ℝ) := by
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  rw [sub_eq_iff_eq_add,div_add_one (by positivity)]
  ring

#print axioms increment
#print axioms log_increment
end Bounds544.Shearer
