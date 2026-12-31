import ErdosGraph3.RatioColorSeries

/-!
# Dimensionless versions of both extremal quantities

Use natural logarithms until the final change to base two. Compare
the chromatic maximum at n with the minimum product at another order.
-/

noncomputable section
namespace Bounds627.Scale
open Finset Real Filter Bounds627
open scoped Topology
open scoped Classical

variable {k m n i j : ℕ} {a b r s t w x y z ε : ℝ}

def chrom (n : ℕ) := (log n)^2 / n * maxChromaticCliqueRatio n

def prod (n : ℕ) := (log n)^2 / p n

lemma prod_nn (n : ℕ) : 0 ≤ prod n := by unfold prod;positivity

lemma lower (i : 0 < n) : prod n ≤ chrom n := by
  have g := mul_le_mul_of_nonneg_left (Bounds627.lower i)
    (by positivity : 0 ≤ (log n)^2 / n)
  refine le_trans ?_ g
  rw [←mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
  exact le_rfl

theorem estimate (i : 0 < n) (j : 0 < m)
    (l : log n ≤ r * log m) (e : (m:ℝ)*(log n)^2 ≤ w * n) :
    chrom n ≤ w + r^2 * prod m := by
  have g := mul_le_mul_of_nonneg_left (cutoff i j)
    (by positivity : 0 ≤ (log n)^2 / n)
  have s := pow_le_pow_left₀ (log_natCast_nonneg _) l 2
  rw [mul_pow] at s
  have u := div_le_div_of_nonneg_right s (by positivity : 0 ≤ (p m:ℝ))
  rw [mul_div_assoc] at u
  rw [mul_add,←mul_div_assoc,div_mul_cancel₀ _ (by positivity),div_mul_eq_mul_div _ _ (m:ℝ)] at g
  refine g.trans (add_le_add ((div_le_iff₀ (Nat.cast_pos.mpr i : 0 < (n:ℝ))).mpr ?_) u)
  simpa only [mul_comm] using e
#print axioms lower
#print axioms estimate
end Bounds627.Scale
