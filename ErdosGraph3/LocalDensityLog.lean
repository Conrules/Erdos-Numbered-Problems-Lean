import ErdosGraph3.LocalDensityEstimate

/-!
# Isolating the logarithmic term

For fixed p and r the finite estimate is at most a constant
times the selected power of n times log n.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

def cost (p r : ℕ) := (↑(2*r+3:ℕ)+1:ℝ)*5*(log (A p r)+slope p r) + 1

lemma cost_pos (p r : ℕ) : 0 < cost p r := by
  have i := log_nonneg (show 1 ≤ A p r by linarith only [A_large p r])
  have j := slope_nonneg p r
  unfold cost
  positivity

lemma log_scale (p r : ℕ) (l : 1 ≤ n) :
    log (scale p r n) = log (A p r) + slope p r * log n := by
  have a : 0 < A p r := by linarith only [A_large p r]
  have b : (0:ℝ) < n := by exact_mod_cast l
  rw [scale,log_mul a.ne' (by positivity),log_rpow b]

lemma cost_bound (p r : ℕ) (l : 1 ≤ n) (u : 1 ≤ log n) :
    estimate p r n ≤ cost p r * scale p r n * log n := by
  have a := scale_large p r l
  have b : 0 ≤ log (scale p r n) := log_nonneg (by linarith)
  have c : log (scale p r n) ≤ (log (A p r)+slope p r) * log n := by
    rw [log_scale p r l,add_mul]
    exact add_le_add (le_mul_of_one_le_right
      (log_nonneg (show 1 ≤ A p r by linarith only [A_large p r])) u) le_rfl
  have e : (↑(2*r+3:ℕ)+1:ℝ) * (4*scale p r n+1) * log (scale p r n) ≤
      (↑(2*r+3:ℕ)+1:ℝ) * (5*scale p r n) * ((log (A p r)+slope p r) * log n) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [a]) (by positivity)) c b
      (by have : 0 < scale p r n := by linarith only [a]
          positivity)
  have f := mul_le_mul a u zero_le_one (by linarith)
  unfold estimate cost
  linarith only [e,f]
#print axioms log_scale
#print axioms cost_bound
end Bounds667
