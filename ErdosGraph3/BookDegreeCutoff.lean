import ErdosGraph3.BookDegreeScale

/-!
# A uniform logarithmic lower bound for the threshold

For fixed m the logarithmic estimate is weakest at t = 1.
No constant in the conclusion depends on t.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

lemma ratio (p : 1 ≤ t) (q : 2 ≤ m) :
    log (((m:ℝ)+2)/4) ≤ log (((t:ℝ)*m+2)/(t+3)) := by
  have u : 1 ≤ (t:ℝ) := by exact_mod_cast p
  have v : 2 ≤ (m:ℝ) := by exact_mod_cast q
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 3*(m:ℝ)-2 by linarith)]

theorem cutoff (p : 1 ≤ t) (q : 2 ≤ m) :
    m * log (((m:ℝ)+2)/4) ≤ threshold t m := by
  have g : t+1 ≤ t*m := by nlinarith
  have h := shifted g
  have a := congrArg Nat.cast (α := ℕ) (β := ℝ) (size_identity p (show 1 ≤ m by omega))
  push_cast at a
  rw [excess_eq g] at h
  push_cast at h
  rw [show (t:ℝ)+1+2 = t+3 by ring] at h
  refine (mul_le_mul_of_nonneg_left ((ratio p q).trans h) (Nat.cast_nonneg m)).trans ?_
  rw [← mul_assoc,threshold]
  apply mul_le_mul_of_nonneg_right _ (positive _ _).le
  linarith only [a,show 0 ≤ (t:ℝ)*m by positivity]
#print axioms ratio
#print axioms cutoff
end Bounds159.Weight
