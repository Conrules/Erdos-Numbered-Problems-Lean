import ErdosGraph3.PrimeWindowKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rotating the boundary values of a complex function

The test consists of the real part after modulation,
integrated against a triangle. For the principal part we use
an explicit real expression in sine and cosine.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

variable {T u x d η : ℝ}

def phase (x t : ℝ) := Complex.exp (↑(t*x) * Complex.I)

@[fun_prop] lemma cont_phase (x : ℝ) : Continuous (phase x) := by
  unfold phase
  fun_prop

@[simp] lemma phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (x y t : ℝ) : phase (x+y) t = phase x t * phase y t := by
  rw [phase,phase,phase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma phase_re (x t : ℝ) : (phase x t).re = cos (t*x) := Complex.exp_ofReal_mul_I_re _

lemma phase_im (x t : ℝ) : (phase x t).im = sin (t*x) := Complex.exp_ofReal_mul_I_im _

def wave (T x : ℝ) (f : ℝ → ℂ) (t : ℝ) := (T-t)*(phase x t * f t).re

def B (T x : ℝ) (f : ℝ → ℂ) := ∫ t in (0:ℝ)..T, wave T x f t

@[fun_prop] lemma cont_wave (T x : ℝ) {f : ℝ → ℂ} (h : Continuous f) :
    Continuous (wave T x f) := by
  unfold wave
  fun_prop

lemma B_add (T x : ℝ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    B T x (fun t => f t + g t) = B T x f + B T x g := by
  rw [B,B,B,← intervalIntegral.integral_add
    ((cont_wave T x hf).intervalIntegrable _ _) ((cont_wave T x hg).intervalIntegrable _ _)]
  simp only [wave,mul_add,Complex.add_re]

lemma B_real_mul (T x c : ℝ) (f : ℝ → ℂ) :
    B T x (fun t => (c:ℂ)*f t) = c*B T x f := by
  rw [B,B,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [wave,mul_left_comm (phase x t) (c:ℂ),Complex.re_ofReal_mul]
  ring

def z (d t : ℝ) : ℂ := ↑d + ↑t * Complex.I

@[simp] lemma z_re (d t : ℝ) : (z d t).re = d := by simp [z]

@[simp] lemma z_im (d t : ℝ) : (z d t).im = t := by simp [z]

lemma z_ne (hd : 0 < d) (t : ℝ) : z d t ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  simp [hd.ne'] at this

def pole (d t : ℝ) : ℂ := (z d t)⁻¹

lemma pole_cont (hd : 0 < d) : Continuous (pole d) :=
  (show Continuous (z d) by unfold z; fun_prop).inv₀ (z_ne hd)

def rot (d x t : ℝ) := (d*cos (t*x)+t*sin (t*x))/(d^2+t^2)

lemma wave_pole (T x d t : ℝ) : wave T x (pole d) t = (T-t)*rot d x t := by
  rw [wave,pole,← div_eq_mul_inv,Complex.div_re,phase_re,phase_im]
  simp only [z_re,z_im,Complex.normSq_apply,rot,pow_two]
  ring

#print axioms B_add
#print axioms B_real_mul
#print axioms wave_pole
end Bounds766.PrimeWindow
