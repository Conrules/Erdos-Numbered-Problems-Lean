import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# A frequency cutoff with a positive kernel

The cosine transform of the triangle on [0,T] is nonnegative.
Outside any fixed window it is dominated by two translates of
the same kernel at bandwidth one, with a constant independent of T.
We work on the half interval to avoid the corner at frequency zero.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

variable {T u x d η : ℝ}

def K (T u : ℝ) := ∫ t in (0:ℝ)..T, (T-t)*cos (t*u)

lemma cont_K (T : ℝ) : Continuous (K T) := by
  unfold K
  fun_prop

lemma identity (T u : ℝ) : u^2*K T u = 1-cos (T*u) := by
  let f := fun t : ℝ => u*(T-t)*sin (t*u) - cos (t*u)
  have h (t : ℝ) : HasDerivAt f (u^2*((T-t)*cos (t*u))) t := by
    have a := (hasDerivAt_id' t).mul_const u
    have b := ((hasDerivAt_id' t).const_sub T).const_mul u
    unfold f
    convert! (b.mul a.sin).sub a.cos using 1
    all_goals first | rfl | ring
  rw [K,← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (fun t _ => h t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f]
  ring

lemma nonneg (ht : 0 ≤ T) (u : ℝ) : 0 ≤ K T u := by
  by_cases e : u = 0
  · subst u
    exact intervalIntegral.integral_nonneg ht fun t h => by
      simpa using sub_nonneg.mpr h.2
  exact nonneg_of_mul_nonneg_right ((identity T u).symm ▸ sub_nonneg.mpr (cos_le_one _))
    (sq_pos_of_ne_zero e)

lemma at_one (u : ℝ) : K 1 u ≤ 1 := by
  have h : K 1 u ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (continuous_const.intervalIntegrable _ _)
    intro t ht
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (cos_le_one _)).trans
      (sub_le_self _ ht.1)
  simpa using h

lemma bound (u : ℝ) : K 1 u ≤ 3 * (1 / (1+u^2)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < 1+u^2)]
  linarith only [at_one u,identity 1 u,neg_one_le_cos (1*u)]

def cost (η : ℝ) := (1+π/η)^2

lemma cost_pos (h : 0 < η) : 0 < cost η := by unfold cost; positivity

lemma compare (h : 0 < η) (a : η ≤ |u|) (T : ℝ) :
    K T u ≤ cost η * (K 1 u + K 1 (u+π)) := by
  have v : 0 < |u| := h.trans_le a
  have m : (u+π)^2 ≤ u^2*cost η := by
    have w : |u+π| ≤ |u| * (1+π/η) := by
      apply (abs_add_le u π).trans
      rw [abs_of_pos pi_pos,mul_add,mul_one,← mul_div_assoc]
      exact add_le_add le_rfl ((le_div_iff₀ h).mpr (by nlinarith [pi_pos]))
    simpa only [sq_abs,mul_pow,cost] using pow_le_pow_left₀ (abs_nonneg _) w 2
  have b : u^2 ≤ u^2*cost η := by
    apply le_mul_of_one_le_right (sq_nonneg _)
    have : 0 ≤ π/η := by positivity
    unfold cost
    nlinarith
  have r : u^2*K 1 u+(u+π)^2*K 1 (u+π) = 2 := by
    rw [identity,identity,one_mul,one_mul,cos_add_pi]
    ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (abs_pos.mp v))
  rw [identity]
  linarith only [r,neg_one_le_cos (T*u),
    mul_le_mul_of_nonneg_right b (nonneg zero_le_one u),
    mul_le_mul_of_nonneg_right m (nonneg zero_le_one (u+π))]

#print axioms identity
#print axioms nonneg
#print axioms bound
#print axioms compare
end Bounds766.PrimeWindow
