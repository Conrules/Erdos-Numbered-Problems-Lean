import ErdosGraph3.PrimeWindowPhase

/-!
# The triangle test detects an atom of a positive sum

Termwise integration is justified by the summable weights.
The contribution of an atom at y is its weight times K(T,x-y).
A violation of the comparison inequality forces an atom
strictly inside the window.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

variable {T u x d η : ℝ}

variable {a y : ℕ → ℝ} {g : ℝ → ℂ}

lemma harmonic (b y x t : ℝ) :
    (phase x t*((b:ℂ)*phase (-y) t)).re = b*cos (t*(x-y)) := by
  rw [mul_left_comm,← phase_add,Complex.re_ofReal_mul,phase_re,sub_eq_add_neg]

lemma series (h : ∀ t, HasSum (fun n => (a n:ℂ)*phase (-y n) t) (g t))
    (T x t : ℝ) :
    HasSum (fun n => a n*((T-t)*cos (t*(x-y n)))) (wave T x g t) := by
  have r := (Complex.hasSum_re ((h t).mul_left (phase x t))).mul_left (T-t)
  simp_rw [harmonic,mul_left_comm (T-t) (a _)] at r
  exact r

theorem integrate_series (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (h : ∀ t, HasSum (fun n => (a n:ℂ)*phase (-y n) t) (g t))
    (ht : 0 ≤ T) (x : ℝ) :
    HasSum (fun n => a n*K T (x-y n)) (B T x g) := by
  simp_rw [K,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => a n*T)
  · intro n
    exact (show Continuous (fun t : ℝ => a n*((T-t)*cos (t*(x-y n)))) by
      fun_prop).aestronglyMeasurable
  · intro n
    filter_upwards with t bt
    rw [uIoc_of_le ht] at bt
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (ha n),
      abs_of_nonneg (sub_nonneg.mpr bt.2)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (sub_nonneg.mpr bt.2) (abs_cos_le_one _)).trans
        (sub_le_self _ bt.1.le)) (ha n)
  · exact ae_of_all _ fun _ _ => hs.mul_right T
  · exact intervalIntegrable_const
  exact ae_of_all _ fun t _ => series h T x t

theorem atom (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (h : ∀ t, HasSum (fun n => (a n:ℂ)*phase (-y n) t) (g t))
    (ht : 0 ≤ T) (he : 0 < η)
    (test : cost η*(B 1 x g + B 1 (x+π) g) < B T x g) :
    ∃ n, 0 < a n ∧ |x-y n| < η := by
  by_contra! no
  have i := integrate_series ha hs h zero_le_one
  refine test.not_ge (hasSum_le (fun n => ?_) (integrate_series ha hs h ht x)
    (((i x).add (i (x+π))).mul_left (cost η)))
  by_cases p : 0 < a n
  · have b := mul_le_mul_of_nonneg_left (compare he (no n p) T) p.le
    rw [show x-y n+π = x+π-y n by ring] at b
    linarith only [b]
  simp [(ha n).antisymm' (not_lt.mp p)]

#print axioms integrate_series
#print axioms atom
end Bounds766.PrimeWindow
