import ErdosGraph3.PlaneWeightsInitial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Choosing the number of steps

Keep the mean exactly t while making the step size
small enough for both the sampling budget and the
exponential estimates.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

lemma steps (a : 4 ≤ t) (p : 1 ≤ x) (h : 0 ≤ z) :
    ∃ (k : ℕ) (α β : ℝ), 0 ≤ α ∧ α*z ≤ 1 ∧ α*x = β ∧
      0 ≤ β ∧ β ≤ 1/2 ∧ k*β = t ∧ t*β ≤ 1/100 := by
  have u : 0 < t := by linarith
  have v : 0 < x := by linarith
  obtain ⟨k,g⟩ := exists_nat_gt (100*t*t + t*z + 2*t)
  have r : 0 < (k:ℝ) := lt_trans (by positivity) g
  have b : t/k * z ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one r]
    nlinarith
  have e : t/k ≤ 1/2 := by
    rw [div_le_iff₀ r]
    nlinarith
  have c : t*(t/k) ≤ 1/100 := by
    rw [←mul_div_assoc,div_le_iff₀ r]
    nlinarith
  refine ⟨k,t/k/x,t/k,by positivity,?_,div_mul_cancel₀ _ v.ne',by positivity,e,
    mul_div_cancel₀ _ r.ne',c⟩
  rw [div_mul_eq_mul_div,div_le_one v]
  exact b.trans p
#print axioms steps
end Bounds1159.Greedy
