import ErdosGraph3.OddPrior

/-!
# An affine bound on the one-coordinate sum

Keep the affine estimate through the summation over winners.
This saves the cost of estimating each winner separately.
-/

namespace Bounds609.Race
open Sharp
open Sample (avg den)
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
theorem linear_factor {L : ℕ} (hL : 0 < L) {ρ : ℝ} (hr : 0 ≤ ρ)
    {m : ℕ} (hm : (m:ℝ) ≤ ρ) (hmL : m ≤ L) :
    avg (fun j : Fin L => factor ρ (den j)) ≤
      ((L:ℝ) + 7/4 - 13/35 * m) / L := by
  rw [avg,Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  change (∑ j : Fin L, factor ρ (j.val + 1)) ≤ _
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
    linarith
  · have hz (j : Fin L) : factor ρ (j.val+1) = 0 := by
      have ha : (j.val:ℝ)+1 ≤ L := by exact_mod_cast j.isLt
      exact if_neg (show ¬ ρ ≤ j.val+1 by linarith)
    simp only [hz,sum_const_zero]
    linarith [show (m:ℝ) ≤ L by exact_mod_cast hmL]

#print axioms linear_factor
end
end Bounds609.Race
