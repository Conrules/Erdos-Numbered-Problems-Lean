import ErdosGraph3.PrimeWindowPhase
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Boundary cancellation by the Riemann–Lebesgue lemma

The order of the limits matters. First take a large
translation x for the continuous boundary function.
Then take a sufficiently small positive displacement d,
which may depend on x.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

open scoped FourierTransform

variable {T u x d η : ℝ}

def window (T : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (Ioc 0 T).indicator (fun t => ↑(T-t)*f t)

def freq (x : ℝ) := x / (-2*π)

lemma freq_large : Tendsto freq atTop (cocompact ℝ) :=
  (tendsto_id.atTop_div_const_of_neg (show -2*π < 0 by have := pi_pos; linarith)).mono_right
    atBot_le_cocompact

lemma fourier_eq (ht : 0 ≤ T) (x : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    B T x f = (𝓕 (window T f) (freq x)).re := by
  let g := fun t : ℝ => (↑(T-t):ℂ)*(phase x t*f t)
  have hg : Continuous g := by unfold g; fun_prop
  have hi : IntegrableOn g (Ioc 0 T) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have a : B T x f = (∫ t in Ioc 0 T, g t).re := by
    rw [B,intervalIntegral.integral_of_le ht]
    have e : wave T x f = fun t => (g t).re := by
      ext t
      exact (Complex.re_ofReal_mul _ _).symm
    rw [e]
    exact integral_re (𝕜 := ℂ) hi
  rw [a,← integral_indicator measurableSet_Ioc,Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have r : -2*π*t*freq x = t*x := by
    unfold freq
    have := pi_pos
    field_simp
  rw [r,smul_eq_mul]
  by_cases h : t ∈ Ioc 0 T
  · rw [window,indicator_of_mem h,indicator_of_mem h]
    exact mul_left_comm _ _ _
  rw [window,indicator_of_notMem h,indicator_of_notMem h,mul_zero]

lemma decay (ht : 0 ≤ T) {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun x => B T x f) atTop (𝓝 0) := by
  have h := (Real.zero_at_infty_fourier (window T f)).comp freq_large
  simpa only [Function.comp_def,Complex.zero_re,← fourier_eq ht _ hf] using
    (Complex.continuous_re.tendsto 0).comp h

lemma cont_B (T x : ℝ) {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun d => B T x (f d)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry at hf ⊢
  unfold wave
  fun_prop

theorem boundary (ht : 0 ≤ T) {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) :
    ∀ᶠ x in atTop, ∀ᶠ d in 𝓝[>] (0:ℝ), |B T x (f d)| < 1 := by
  have h := (decay ht (f := f 0) (hf.uncurry_left _)).abs
  rw [abs_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with x hx
  exact (((cont_B T x hf).abs.continuousAt.tendsto).eventually (gt_mem_nhds hx)).filter_mono
    nhdsWithin_le_nhds

#print axioms fourier_eq
#print axioms decay
#print axioms cont_B
#print axioms boundary
end Bounds766.PrimeWindow
