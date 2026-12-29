import ErdosGraph3.PrimeWindowKernel

/-!
# Estimates for the pole at frequency zero

For the boundary displacement d, the real part of (d+it)⁻¹
is the Cauchy kernel. Its triangular integral is at least T/4
if d ≤ T/2. At bandwidth one both this integral and
the integral of the Fourier kernel have absolute bounds.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

variable {T u x d η : ℝ}

def cauchy (d t : ℝ) := d/(d^2+t^2)

lemma positive (hd : 0 < d) (t : ℝ) : 0 < d^2+t^2 := by positivity

lemma cauchy_cont (hd : 0 < d) : Continuous (cauchy d) := by
  unfold cauchy
  exact continuous_const.div (by fun_prop) fun t => (positive hd t).ne'

lemma cauchy_integral (hd : 0 < d) (x : ℝ) :
    ∫ t in (0:ℝ)..x, cauchy d t = arctan (x/d) := by
  have h (t : ℝ) : HasDerivAt (fun u : ℝ => arctan (u/d)) (cauchy d t) t := by
    convert! ((hasDerivAt_id' t).div_const d).arctan using 1
    unfold cauchy
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((cauchy_cont hd).intervalIntegrable _ _)]
  simp

def start (T d : ℝ) := ∫ t in (0:ℝ)..T, (T-t)*cauchy d t

lemma start_upper (hd : 0 < d) : start 1 d ≤ π/2 := by
  apply le_trans _ ((cauchy_integral hd 1).le.trans (arctan_lt_pi_div_two _).le)
  unfold start
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.sub continuous_id').mul (cauchy_cont hd) |>.intervalIntegrable _ _)
    ((cauchy_cont hd).intervalIntegrable _ _)
  intro t ht
  exact mul_le_of_le_one_left (div_nonneg hd.le (positive hd _).le) (sub_le_self _ ht.1)

lemma start_lower (hd : 0 < d) (ht : 2*d ≤ T) : T/4 ≤ start T d := by
  have dt : d ≤ T := by linarith
  have k : Continuous (fun t => (T-t)*cauchy d t) :=
    (continuous_const.sub continuous_id').mul (cauchy_cont hd)
  have l : (∫ _ in (0:ℝ)..d, T/2*(1/(2*d))) ≤
      ∫ t in (0:ℝ)..d, (T-t)*cauchy d t := by
    apply intervalIntegral.integral_mono_on hd.le (continuous_const.intervalIntegrable _ _)
      (k.intervalIntegrable _ _)
    intro t h
    have a : 1/(2*d) ≤ cauchy d t := by
      apply (div_le_div_iff₀ (by positivity) (positive hd _)).mpr
      nlinarith [h.1,h.2]
    exact mul_le_mul (by linarith [h.2]) a (by positivity) (by linarith [h.2])
  have r : 0 ≤ ∫ t in d..T, (T-t)*cauchy d t :=
    intervalIntegral.integral_nonneg dt fun t h =>
      mul_nonneg (sub_nonneg.mpr h.2) (div_nonneg hd.le (positive hd _).le)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at l
  rw [start,← intervalIntegral.integral_add_adjacent_intervals
    (k.intervalIntegrable 0 d) (k.intervalIntegrable d T)]
  have e : d*(T/2*(1/(2*d))) = T/4 := by field_simp; ring
  linarith only [l,r,e]

lemma kernel_integral (hx : 0 ≤ x) : (∫ t in (0:ℝ)..x, K 1 t) ≤ 3*(π/2) := by
  have c := cauchy_cont zero_lt_one
  have l : (∫ t in (0:ℝ)..x, K 1 t) ≤ ∫ t in (0:ℝ)..x, 3*cauchy 1 t := by
    apply intervalIntegral.integral_mono_on hx ((cont_K _).intervalIntegrable _ _)
      ((continuous_const.mul c).intervalIntegrable _ _)
    exact fun t _ => by simpa [cauchy] using bound t
  rw [intervalIntegral.integral_const_mul,cauchy_integral zero_lt_one] at l
  exact l.trans (mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le (by norm_num))

#print axioms start_lower
#print axioms start_upper
#print axioms kernel_integral
end Bounds766.PrimeWindow
