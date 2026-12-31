import ErdosGraph3.RamseyInverseLower

/-!
# Positivity of any limiting exponent

The entropy upper bound for F gives a strictly positive lower bound
for the logarithmic growth exponent of the corresponding threshold.
-/

noncomputable section
namespace RamseyGaps.Inverse
open Filter Real
open scoped Topology
open scoped Classical

variable {B D : ℕ → ℕ} {m n k : ℕ} {r c : ℝ}

variable {α β : ℝ}

open Bounds563 Bounds563.Entropy

theorem growth (h : Dual (fun n => F n α) D) (a : 0 ≤ α) (b : α < 1/2) :
    ∀ᶠ m : ℕ in atTop, exp (rate α/2) < (D m:ℝ) ^ (1/(m:ℝ)) := by
  have r := rate_pos b
  filter_upwards [h.bracket_right,h.right.eventually (Upper.upper a b),
    eventually_gt_atTop (0:ℕ)] with m i j k
  have f : 0 < (m:ℝ) := Nat.cast_pos.mpr k
  have t := lt_trans (Nat.cast_lt.mpr i.2.2.2 : (m:ℝ) < F (D m) α) j
  rw [div_mul_eq_mul_div,lt_div_iff₀ r] at t
  rw [power_log (by have := i.1;omega),exp_lt_exp,lt_div_iff₀ f]
  linarith only [t]

theorem limit_lower (h : Dual (fun n => F n α) D) (a : 0 ≤ α) (b : α < 1/2)
    (g : Tendsto (fun m : ℕ => (D m:ℝ) ^ (1/(m:ℝ))) atTop (𝓝 r)) :
    exp (rate α/2) ≤ r :=
  le_of_tendsto_of_tendsto tendsto_const_nhds g ((growth h a b).mono fun _ j => j.le)

theorem exists_iff (h : Dual (fun n => F n α) D) (a : 0 ≤ α) (b : α < 1/2) :
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (F n α:ℝ) / log n) atTop (𝓝 c)) ↔
    ∃ r : ℝ, Tendsto (fun m : ℕ => (D m:ℝ) ^ (1/(m:ℝ))) atTop (𝓝 r) := by
  constructor
  · rintro ⟨c,p,t⟩
    exact ⟨_,(h.root p).mp t⟩
  rintro ⟨r,t⟩
  have w : 1 < r := lt_of_lt_of_le (one_lt_exp_iff.mpr (half_pos (rate_pos b)))
    (limit_lower h a b t)
  have p := one_div_pos.mpr (log_pos w)
  refine ⟨_,p,(h.root p).mpr ?_⟩
  rwa [one_div_one_div,exp_log (by linarith : 0 < r)]
#print axioms growth
#print axioms limit_lower
#print axioms exists_iff
end RamseyGaps.Inverse
