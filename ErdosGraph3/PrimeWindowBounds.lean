import ErdosGraph3.PrimeWindowPole

/-!
# Uniform estimates on the principal part

At unit bandwidth the pole integral is bounded uniformly
for all nonnegative translations. At arbitrary bandwidth
it grows at least linearly provided d is small enough.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

variable {T u x d η : ℝ}

lemma pole_lower (hd : 0 < d) (ht : 2*d ≤ T) (hx : 0 ≤ x) (small : exp (d*x) ≤ 2) :
    T/8 ≤ B T x (pole d) := by
  have h : 0 ≤ T := by linarith
  have s : 0 ≤ ∫ v in (0:ℝ)..x, exp (d*v)*K T v :=
    intervalIntegral.integral_nonneg_of_forall hx fun v =>
      mul_nonneg (exp_pos _).le (nonneg h _)
  apply le_of_mul_le_mul_left _ (exp_pos (d*x))
  rw [pole_formula hd]
  linarith only [s,start_lower hd ht,mul_le_mul_of_nonneg_right small h]

lemma pole_upper (hd : 0 < d) (hx : 0 ≤ x) :
    B 1 x (pole d) ≤ 2*π := by
  have hc := cont_K 1
  have s : (∫ v in (0:ℝ)..x, exp (d*v)*K 1 v) ≤
      ∫ v in (0:ℝ)..x, exp (d*x)*K 1 v := by
    apply intervalIntegral.integral_mono_on hx
      ((Continuous.mul (by fun_prop) hc).intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 hd.le)) (nonneg zero_le_one _)
  rw [intervalIntegral.integral_const_mul] at s
  have i : 1 ≤ exp (d*x) := one_le_exp (by positivity)
  apply le_of_mul_le_mul_left _ (exp_pos (d*x))
  rw [pole_formula hd]
  linarith only [start_upper hd,s,mul_le_mul_of_nonneg_right i pi_pos.le,
    mul_le_mul_of_nonneg_left (kernel_integral hx) (exp_pos (d*x)).le]

#print axioms pole_lower
#print axioms pole_upper
end Bounds766.PrimeWindow
