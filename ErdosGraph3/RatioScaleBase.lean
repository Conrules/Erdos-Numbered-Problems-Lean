import ErdosGraph3.RatioScaleRounding
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Returning to the normalization of Erdős 627

If log P(k)/k tends to r, the limit in the question is (r/log 2)²,
and conversely for r nonnegative.
-/

noncomputable section
namespace Bounds627.Scale
open Finset Real Filter Bounds627
open scoped Topology
open scoped Classical

variable {k m n i j : ℕ} {a b r s t w x y z ε : ℝ}

def normalized (n : ℕ) :=
  maxChromaticCliqueRatio n / ((n:ℝ) / Real.logb 2 n ^ 2)

lemma normalize (n : ℕ) : normalized n = chrom n / (log 2)^2 := by
  simp only [normalized,chrom,Real.logb,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_pow,inv_pow]
  ring

lemma base_change :
    Tendsto normalized atTop (𝓝 r) ↔ Tendsto chrom atTop (𝓝 (r * (log 2)^2)) := by
  have p : 0 < (log 2)^2 := pow_pos (log_pos (by norm_num)) _
  constructor
  · intro t
    refine (t.mul_const ((log 2)^2)).congr fun n => ?_
    rw [normalize,div_mul_cancel₀ _ p.ne']
  intro t
  have g := t.div_const ((log 2)^2)
  rw [mul_div_cancel_right₀ _ p.ne'] at g
  exact g.congr fun n => (normalize n).symm

lemma threshold_iff (a : 0 ≤ r) :
    Tendsto chrom atTop (𝓝 (r^2)) ↔
    Tendsto (fun k : ℕ => log (P k) / k) atTop (𝓝 r) := by
  rw [equivalence,squared a]
  exact ⟨dual.to_right,dual.to_left⟩

theorem fixed (a : 0 ≤ r) :
    Tendsto normalized atTop (𝓝 ((r/log 2)^2)) ↔
    Tendsto (fun k : ℕ => log (P k) / k) atTop (𝓝 r) := by
  have l := log_pos (show (1:ℝ) < 2 by norm_num)
  rw [base_change,div_pow,div_mul_cancel₀ _ (pow_pos l 2).ne',threshold_iff a]
#print axioms normalize
#print axioms base_change
#print axioms threshold_iff
#print axioms fixed
end Bounds627.Scale
