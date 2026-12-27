import ErdosGraph3.OddDiscount

/-!
# Discrete sum of the discounted weights

The same potential extends linearly below the first permitted
denominator. This also handles nonintegral cutoffs.
-/

namespace Bounds609.Sharp
open Real Finset
noncomputable section

private def budget (ρ j : ℝ) : ℝ :=
  if ρ ≤ j then tail ρ j else j + 3/4 - 13*ρ/35

private lemma budget_max {j ρ : ℝ} (hj : 0 < j) (hr : 0 ≤ ρ) :
    budget ρ j ≤ j + 3/4 - 13*ρ/35 := by
  unfold budget
  split
  next h => exact (tail_bound hj hr h).2
  · exact le_rfl

private lemma budget_step {j ρ : ℝ} (hj : 0 < j) (hr : 0 ≤ ρ) :
    factor ρ j ≤ 1 + (budget ρ j - budget ρ (j+1)) := by
  by_cases h : ρ ≤ j
  · unfold factor budget
    rw [if_pos h,if_pos h,if_pos (show ρ ≤ j+1 by linarith)]
    exact tail_step hj hr h
  · rw [factor,if_neg h,budget,if_neg h]
    linarith [budget_max (j := j+1) (by positivity) hr]

/-- One-centre bound, with the endpoint error independent of ρ. -/
theorem mean_factor {L : ℕ} (hL : 0 < L) {ρ : ℝ} (hr : 0 ≤ ρ) :
    (∑ j : Fin L, factor ρ (j.val + 1)) / L ≤
      exp ((7/4 - 13*ρ/35) / L) := by
  have h : (0:ℝ) < L := by positivity
  by_cases hcut : ρ ≤ L
  · have hs : ∑ j : Fin L, factor ρ (j.val + 1) ≤ L + (7/4 - 13*ρ/35) := by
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
            exact (tail_bound (by positivity) hr (by linarith)).1
          linarith [budget_max (j := 1) (by norm_num) hr]
    refine (div_le_div_of_nonneg_right hs h.le).trans ?_
    rw [add_div,div_self h.ne',add_comm]
    exact add_one_le_exp _
  · have hz (j : Fin L) : factor ρ (j.val+1) = 0 := by
      have ha : (j.val:ℝ)+1 ≤ L := by exact_mod_cast j.isLt
      exact if_neg (show ¬ ρ ≤ j.val+1 by linarith)
    simp only [hz,sum_const_zero,zero_div]
    exact (exp_pos _).le

#print axioms mean_factor
end
end Bounds609.Sharp
