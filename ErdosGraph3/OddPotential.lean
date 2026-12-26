import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Reciprocal sampling for Erdős 609

Give each centre a uniform independent denominator j in {1,...,L}.
For a proposed largest amplitude M, set ρ = μ/M at this centre.
The admissible amplitudes have j ≥ ρ. The quadratic discount in
reward makes the exponential moment inexpensive even in a tie.
-/

namespace Bounds609.Sample
open Real Finset
noncomputable section

def reward (u : ℝ) : ℝ := (2*u-u^2)*3/8
def factor (ρ j : ℝ) : ℝ :=
  if ρ ≤ j then exp (reward ((ρ/j)^2)) else 0

theorem reward_exp {u : ℝ} (hu : 0 ≤ u) : exp (reward u) ≤ 1 + 3*u/4 := by
  rw [← Real.le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity))
  rw [le_div_iff₀ (by positivity)]
  unfold reward
  nlinarith [pow_nonneg hu 3]

theorem factor_nonneg (ρ j : ℝ) : 0 ≤ factor ρ j := by
  unfold factor
  split
  · exact (exp_pos _).le
  · exact le_rfl

private def budget (ρ j : ℝ) : ℝ :=
  if ρ ≤ j then 3/4 * (ρ^2/j + (ρ/j)^2) else j + 3/4 - ρ/4

private lemma budget_max {j ρ : ℝ} (hj : 0 < j) (hr : 0 ≤ ρ) :
    budget ρ j ≤ j + 3/4 - ρ/4 := by
  unfold budget
  split
  next h =>
    have u : ρ^2/j ≤ ρ := by rw [div_le_iff₀ hj]; nlinarith
    have v : (ρ/j)^2 ≤ 1 := pow_le_one₀ (by positivity) (by rwa [div_le_one hj])
    linarith
  · exact le_rfl

private lemma budget_step {j ρ : ℝ} (hj : 0 < j) (hr : 0 ≤ ρ) :
    factor ρ j ≤ 1 + (budget ρ j - budget ρ (j+1)) := by
  by_cases h : ρ ≤ j
  · unfold factor budget
    rw [if_pos h, if_pos h, if_pos (show ρ ≤ j+1 by linarith)]
    refine (reward_exp (sq_nonneg _)).trans ?_
    have v : ρ^2/(j+1)+(ρ/(j+1))^2 ≤ ρ^2/j := by
      field_simp
      nlinarith [sq_nonneg ρ]
    linarith
  · rw [factor,if_neg h,budget,if_neg h]
    linarith [budget_max (j := j+1) (by positivity) hr]

/-- One-centre bound, with the endpoint error independent of ρ. -/
theorem mean_factor {L : ℕ} (hL : 0 < L) {ρ : ℝ} (hr : 0 ≤ ρ) :
    (∑ j : Fin L, factor ρ (j.val + 1)) / L ≤
      exp ((7/4 - ρ/4) / L) := by
  have h : (0:ℝ) < L := by positivity
  by_cases hcut : ρ ≤ L
  · have hs : ∑ j : Fin L, factor ρ (j.val + 1) ≤ L + (7/4 - ρ/4) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => factor ρ (j+1)) L]
      calc
        _ ≤ ∑ j ∈ range L, (1 + (budget ρ (j+1) - budget ρ (↑(j+1:ℕ)+1))) := by
          refine sum_le_sum fun j _ => ?_
          push_cast
          exact budget_step (by positivity) hr
        _ = L + (budget ρ 1 - budget ρ (L+1)) := by
          rw [sum_add_distrib,sum_range_sub' (fun j => budget ρ (j+1)) L]
          simp
        _ ≤ _ := by
          have hv : 0 ≤ budget ρ (L+1) := by
            rw [budget,if_pos (by linarith : ρ ≤ L+1)]
            positivity
          linarith [budget_max (j := 1) (by norm_num) hr]
    refine (div_le_div_of_nonneg_right hs h.le).trans ?_
    rw [add_div,div_self h.ne',add_comm]
    exact add_one_le_exp _
  · have hz (j : Fin L) : factor ρ (j.val+1) = 0 := by
      have ha : (j.val:ℝ)+1 ≤ L := by exact_mod_cast j.isLt
      exact if_neg (show ¬ ρ ≤ j.val+1 by linarith)
    simp only [hz,sum_const_zero,zero_div]
    exact (exp_pos _).le

end
end Bounds609.Sample
