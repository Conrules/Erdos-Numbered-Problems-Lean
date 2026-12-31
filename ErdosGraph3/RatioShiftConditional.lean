import ErdosGraph3.RatioShiftCompatible

/-!
# The conditional result for Erdős 627 with relaxed hypotheses

The last theorem recovers the conditional result of Araujo, Filipe
and Miyazaki, arXiv:2512.16062. The other theorems allow density-zero
exceptional sets, or both exceptions and subexponential slack.
-/

noncomputable section
namespace Bounds627.Shift
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal Bounds627.Area
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ}

theorem conditional_sparse (ℓ : ℝ) (a : Sparse)
    (h : Tendsto (fun k : ℕ => Real.logb 2 (RamseyGaps.diag k) / k) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => maxChromaticCliqueRatio n /
      ((n:ℝ) / Real.logb 2 n ^ 2)) atTop (𝓝 (ℓ^2)) := by
  have p := log_pos (show (1:ℝ) < 2 by norm_num)
  have t : Tendsto (Mesh.slope RamseyGaps.diag) atTop (𝓝 (ℓ*log 2)) := by
    refine (h.mul_const _).congr fun k => ?_
    rw [Real.logb,div_right_comm,div_mul_cancel₀ _ p.ne']
    rfl
  have s : 0 ≤ ℓ * log 2 :=
    ge_of_tendsto t (Eventually.of_forall fun _ => div_nonneg
      (log_natCast_nonneg _) (by positivity))
  have g := (Scale.fixed s).mpr ((same (rare_of_sparse a)).mpr t)
  rw [mul_div_cancel_right₀ _ p.ne'] at g
  exact g

theorem conditional_density (ℓ : ℝ) (a : Tendsto (rate 0) atTop (𝓝 0))
    (h : Tendsto (fun k : ℕ => Real.logb 2 (RamseyGaps.diag k) / k) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => maxChromaticCliqueRatio n /
      ((n:ℝ) / Real.logb 2 n ^ 2)) atTop (𝓝 (ℓ^2)) :=
  conditional_sparse ℓ (almost_everywhere a) h

theorem conditional (ℓ : ℝ)
    (hR : ∀ s t k : ℕ, s*t ≤ k^2 → R s t ≤ RamseyGaps.diag k)
    (hlim : Tendsto (fun k : ℕ => Real.logb 2 (RamseyGaps.diag k) / k) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => maxChromaticCliqueRatio n /
      ((n:ℝ) / Real.logb 2 n ^ 2)) atTop (𝓝 (ℓ^2)) :=
  conditional_density ℓ (pointwise hR) hlim
#print axioms conditional_sparse
#print axioms conditional_density
#print axioms conditional
end Bounds627.Shift
