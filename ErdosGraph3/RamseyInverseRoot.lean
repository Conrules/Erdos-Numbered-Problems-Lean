import ErdosGraph3.RamseyInverseRight

/-!
# Exponential growth and logarithmic inverse growth

This equivalence uses only the threshold relation. It needs no
hypothesis on successive ratios.
-/

noncomputable section
namespace RamseyGaps.Inverse
open Filter Real
open scoped Topology
open scoped Classical

variable {B D : ℕ → ℕ} {m n k : ℕ} {r c : ℝ}

theorem Dual.logarithm (h : Dual B D) (p : 0 < c) :
    Tendsto (fun n : ℕ => (B n:ℝ) / log n) atTop (𝓝 c) ↔
    Tendsto (fun m : ℕ => log (D m) / m) atTop (𝓝 (1/c)) := by
  constructor
  · intro t
    apply h.to_right
    simpa only [inv_div,one_div] using t.inv₀ p.ne'
  intro t
  have g := h.to_left t
  simpa only [inv_div,div_one] using g.inv₀ (by positivity)

lemma power_log (p : 0 < n) (m : ℕ) :
    (n:ℝ) ^ (1/(m:ℝ)) = exp (log n / m) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr p),←mul_div_assoc,mul_one]

theorem Dual.root (h : Dual B D) (p : 0 < c) :
    Tendsto (fun n : ℕ => (B n:ℝ) / log n) atTop (𝓝 c) ↔
    Tendsto (fun m : ℕ => (D m:ℝ) ^ (1/(m:ℝ))) atTop (𝓝 (exp (1/c))) := by
  rw [h.logarithm p]
  constructor
  · intro t
    refine t.rexp.congr' ?_
    filter_upwards [h.right.eventually (eventually_gt_atTop 0)] with m i
    exact (power_log i m).symm
  intro t
  have v := t.log (exp_pos _).ne'
  rw [log_exp] at v
  refine v.congr' ?_
  filter_upwards [h.right.eventually (eventually_gt_atTop 0)] with m i
  simp only [power_log i,log_exp]
#print axioms Dual.logarithm
#print axioms Dual.root
end RamseyGaps.Inverse
