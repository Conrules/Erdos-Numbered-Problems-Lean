import ErdosGraph3.RamseyInverseDual

/-!
# From growth of a threshold to growth of its inverse

A shift of one in the smaller argument is negligible after rescaling.
-/

noncomputable section
namespace RamseyGaps.Inverse
open Filter Real
open scoped Topology
open scoped Classical

variable {B D : ℕ → ℕ} {m n k : ℕ} {r c : ℝ}

lemma shift : Tendsto (fun n : ℕ => ((n-1:ℕ):ℝ)/n) atTop (𝓝 1) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n j
  have p : 0 < (n:ℝ) := by exact_mod_cast j
  rw [Nat.cast_sub (by omega),Nat.cast_one,sub_div,div_self p.ne']

theorem Dual.to_left (h : Dual B D)
    (g : Tendsto (fun m : ℕ => log (D m) / m) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => log n / B n) atTop (𝓝 r) := by
  have f := (g.comp ((tendsto_sub_atTop_nat 1).comp h.left)).mul (shift.comp h.left)
  rw [mul_one] at f
  refine f.squeeze' (g.comp h.left) ?_ ?_
  · filter_upwards [h.bracket_left,h.left.eventually_ge_atTop 2] with n i j
    change log (D (B n-1)) / ((B n-1:ℕ):ℝ) * (((B n-1:ℕ):ℝ)/B n) ≤ log n / B n
    have p : (0:ℝ) < ((B n-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    rw [←mul_div_assoc,div_mul_cancel₀ _ p.ne']
    exact div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr i.1) (Nat.cast_le.mpr i.2.1)) (by positivity)
  filter_upwards [h.bracket_left,eventually_gt_atTop (0:ℕ)] with n i j
  exact div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr j) (Nat.cast_le.mpr i.2.2.le)) (by positivity)
#print axioms shift
#print axioms Dual.to_left
end RamseyGaps.Inverse
