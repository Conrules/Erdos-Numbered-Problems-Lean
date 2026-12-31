import ErdosGraph3.RatioScaleSmall

/-!
# Limits of the logarithmic correction factors

The scales in the two inequalities differ by powers of log n.
-/

noncomputable section
namespace Bounds627.Scale
open Finset Real Filter Bounds627
open scoped Topology
open scoped Classical

variable {k m n i j : ℕ} {a b r s t w x y z ε : ℝ}

lemma logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma vanish (k : ℕ) : Tendsto (fun x : ℝ => (log x)^k / x) atTop (𝓝 0) := by
  simpa only [one_mul,add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero

lemma loglog : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) := by
  simpa only [Function.comp_def,pow_one] using (vanish 1).comp logs

lemma left_one : Tendsto left atTop (𝓝 1) := by
  have h := (loglog.const_mul 4).const_sub 1
  unfold left
  simpa only [← mul_div_assoc,mul_zero,sub_zero] using h

lemma right_one : Tendsto right atTop (𝓝 1) := by
  have h := (loglog.const_mul 5).const_add 1
  unfold right
  simpa only [← mul_div_assoc,mul_zero,add_zero] using h

lemma error_zero : Tendsto error atTop (𝓝 0) := by
  have h := logs.inv_tendsto_atTop.pow 2
  unfold error
  simpa only [Pi.inv_apply,one_div,inv_pow,zero_pow (by decide : 2 ≠ 0)] using h

lemma negligible (r : ℝ) : ∀ᶠ n : ℕ in atTop, r * (log n)^4 ≤ n := by
  have j := ((vanish 4).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul r
  rw [mul_zero] at j
  filter_upwards [j.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n i k
  change r*((log n)^4/(n:ℝ)) < 1 at i
  rw [←mul_div_assoc,div_lt_one (by positivity)] at i
  exact i.le
#print axioms left_one
#print axioms right_one
#print axioms error_zero
#print axioms negligible
end Bounds627.Scale
