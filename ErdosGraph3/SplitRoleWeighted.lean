import ErdosGraph3.SplitRoleElementary

/-!
# Reconstructing with nonuniform comparison errors

A local error proportional to the product of the multiplicities
allows one to pay for the sum of the multiplicities only once
per degree. It is unnecessary to multiply a uniform worst-case
extrapolation bound by a worst-case number of choices.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {I : Type*} {d : ℕ} {s : Finset I} {w : I → ℝ} {M : ℝ} {f : Finset I → ℝ}

theorem weighted_diff
    (b : ∀ v ⊆ s, v.card ≤ d → |f v| ≤ (∏ i ∈ v, w i) * M)
    {u : Finset I} (hu : u ∈ tests s d) :
    |diff f u| ≤ (∏ i ∈ u, (1+w i)) * M := by
  obtain ⟨p,q⟩ := mem_filter.mp hu
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← plus_one,sum_mul]
  apply sum_le_sum
  intro v hv
  have t := mem_powerset.mp hv
  simpa [abs_mul,abs_pow] using b v (t.trans (mem_powerset.mp p))
    ((card_le_card t).trans q)

theorem OrderAtMost.weighted [DecidableEq I] (h : OrderAtMost d f)
    (hm : 0 ≤ M) (p : ∀ i, 0 ≤ w i)
    (b : ∀ v ⊆ s, v.card ≤ d → |f v| ≤ (∏ i ∈ v, w i) * M) :
    |f s| ≤ (1 + ∑ i ∈ s, (1+w i))^d * M := by
  have g : ∑ u ∈ tests s d, diff f u = f s := by
    rw [← recover f s]
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    exact h u (lt_of_not_ge (fun k => hn (mem_filter.mpr ⟨hu,k⟩)))
  rw [← g]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ hu =>
    weighted_diff b hu)).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (elementary_bound (a := fun i => 1 + w i) (fun i => by linarith [p i]) s d) hm

#print axioms OrderAtMost.weighted
end Bounds562.Role
