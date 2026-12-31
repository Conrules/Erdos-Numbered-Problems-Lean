import ErdosGraph3.RamseyInverseLeft

/-!
# From growth of the inverse to growth of the threshold

Comparing D m and D m − 1 costs at most log 2 divided by m.
-/

noncomputable section
namespace RamseyGaps.Inverse
open Filter Real
open scoped Topology
open scoped Classical

variable {B D : ℕ → ℕ} {m n k : ℕ} {r c : ℝ}

lemma log_one_step (p : 2 ≤ n) : log n ≤ log ((n-1:ℕ):ℝ) + log 2 := by
  have q : (0:ℝ) < ((n-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have f : (n:ℝ) ≤ ((n-1:ℕ):ℝ)*2 := by
    exact_mod_cast (show n ≤ (n-1)*2 by omega)
  rw [←log_mul q.ne' (by norm_num)]
  exact log_le_log (Nat.cast_pos.mpr (by omega)) f

theorem Dual.to_right (h : Dual B D)
    (g : Tendsto (fun n : ℕ => log n / B n) atTop (𝓝 r)) :
    Tendsto (fun m : ℕ => log (D m) / m) atTop (𝓝 r) := by
  have t := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (log 2)
  have f := (g.comp ((tendsto_sub_atTop_nat 1).comp h.right)).add t
  rw [mul_zero,add_zero] at f
  refine (g.comp h.right).squeeze' f ?_ ?_
  · filter_upwards [h.bracket_right,eventually_gt_atTop (0:ℕ)] with m i j
    exact div_le_div_of_nonneg_left
      (log_nonneg (by exact_mod_cast (show 1 ≤ D m from le_trans (by decide) i.1)))
      (Nat.cast_pos.mpr j) (Nat.cast_le.mpr i.2.2.2.le)
  filter_upwards [h.bracket_right] with m i
  change log (D m) / m ≤ log ((D m-1:ℕ):ℝ) / B (D m-1) + log 2 * (1/m)
  rw [←mul_div_assoc,mul_one]
  refine (div_le_div_of_nonneg_right (log_one_step i.1) (Nat.cast_nonneg m)).trans ?_
  rw [add_div]
  refine add_le_add ?_ le_rfl
  have p : 1 ≤ D m-1 := by have := i.1;omega
  exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast p))
    (Nat.cast_pos.mpr i.2.1) (Nat.cast_le.mpr i.2.2.1)
#print axioms log_one_step
#print axioms Dual.to_right
end RamseyGaps.Inverse
