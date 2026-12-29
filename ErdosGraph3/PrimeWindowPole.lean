import ErdosGraph3.PrimeWindowPhase
import ErdosGraph3.PrimeWindowInitial

/-!
# Evaluating the contribution of the principal part on a compact rectangle

An elementary primitive and one use of Fubini suffice.
All integrals are over bounded intervals. In particular
we do not need to interchange the limit d → 0 and a pole.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

variable {T u x d η : ℝ}

lemma primitive (hd : 0 < d) (t x : ℝ) :
    HasDerivAt (fun v => exp (d*v)*rot d v t) (exp (d*x)*cos (t*x)) x := by
  have a := (hasDerivAt_id' x).const_mul t
  have b := (hasDerivAt_id' x).const_mul d
  have h := (a.cos.const_mul d).add (a.sin.const_mul t)
  unfold rot
  convert! b.exp.mul (h.div_const (d^2+t^2)) using 1
  have v := (positive hd t).ne'
  simp only [Pi.add_apply]
  field_simp
  ring

lemma primitive_eval (hd : 0 < d) (T t x : ℝ) :
    (∫ v in (0:ℝ)..x, exp (d*v)*((T-t)*cos (t*v))) =
      exp (d*x)*wave T x (pole d) t - (T-t)*cauchy d t := by
  have i : (∫ v in (0:ℝ)..x, exp (d*v)*cos (t*v)) =
      exp (d*x)*rot d x t - exp (d*0)*rot d 0 t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => primitive hd t v)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have u : rot d 0 t = cauchy d t := by simp [rot,cauchy]
  rw [u,mul_zero,exp_zero,one_mul] at i
  simp_rw [mul_left_comm (exp (d*_)) (T-t)]
  rw [intervalIntegral.integral_const_mul,i,wave_pole]
  ring

lemma rect_swap (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (x T : ℝ) :
    (∫ v in (0:ℝ)..x, ∫ t in (0:ℝ)..T, f v t) =
      ∫ t in (0:ℝ)..T, ∫ v in (0:ℝ)..x, f v t := by
  apply intervalIntegral_intervalIntegral_swap
  exact (hf.continuousOn.integrableOn_compact
    ((isCompact_uIcc (a := 0) (b := x)).prod (isCompact_uIcc (a := 0) (b := T)))).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem pole_formula (hd : 0 < d) (x T : ℝ) :
    exp (d*x)*B T x (pole d) =
      start T d + ∫ v in (0:ℝ)..x, exp (d*v)*K T v := by
  have g : Continuous (fun t : ℝ => (T-t)*cauchy d t) :=
    (continuous_const.sub continuous_id').mul (cauchy_cont hd)
  have h : Continuous (fun t => exp (d*x)*wave T x (pole d) t) :=
    continuous_const.mul (cont_wave _ _ (pole_cont hd))
  rw [← sub_eq_iff_eq_add',B,start,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h.intervalIntegrable _ _) (g.intervalIntegrable _ _)]
  simp_rw [K,← intervalIntegral.integral_const_mul]
  rw [rect_swap (fun v t => exp (d*v)*((T-t)*cos (t*v)))
    (by unfold Function.uncurry; fun_prop)]
  exact intervalIntegral.integral_congr (fun t _ => (primitive_eval hd T t x).symm)

#print axioms primitive_eval
#print axioms pole_formula
end Bounds766.PrimeWindow
