import ErdosGraph3.BicliqueEstimateStep

/-!
# An exponential bound for the binomial ratio

This uniform comparison does not require factorial asymptotics.
-/

noncomputable section
namespace Bounds560.Estimate
open Finset Real
open scoped Classical

variable {a b m n k j : ℕ} {t u v r z : ℝ}

lemma ratio (p : 0 < t) (h : t ≤ (k:ℝ)-a+1) :
    ((2*k).choose a:ℝ) ≤ 2^a * exp (cost t a) * (k.choose a:ℝ) := by
  induction a with
  | zero => simp [cost]
  | succ j ih =>
    push_cast at h
    have u : t ≤ (k:ℝ)-j := by linarith
    have f : (j:ℝ) < k := by linarith
    have d : j ≤ k := Nat.cast_le.mp f.le
    have b := ih (by linarith)
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
    rw [update (show j ≤ 2*k by omega),mul_assoc,update d,increase p,pow_succ]
    push_cast
    exact (mul_le_mul_of_nonneg_right b (by linarith)).trans
      ((mul_le_mul_of_nonneg_left (step p u) (by positivity)).trans_eq (by ring))

theorem ratio_exp (p : a ≤ k) (h : (a:ℝ)*(a-1) ≤ 4*((k:ℝ)-a+1)) :
    ((2*k).choose a:ℝ) ≤ 2^a * exp 1 * (k.choose a:ℝ) := by
  have e : 0 < (k:ℝ)-a+1 := by linarith only [(show (a:ℝ) ≤ k from Nat.cast_le.mpr p)]
  refine (ratio (k := k) (a := a) e le_rfl).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)) (by positivity))
  unfold cost
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)
#print axioms ratio
#print axioms ratio_exp
end Bounds560.Estimate
