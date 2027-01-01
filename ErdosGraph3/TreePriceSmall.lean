import ErdosGraph3.TreePriceCross

/-!
# When both budgets put their smaller part on the same side

Compare both small parts with the exactly halved split. At one
half the gain and deficit estimates apply simultaneously.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

lemma gain_mono (h : Tilt z w) (a : 0 < x) (b : x ≤ y) :
    gain z w x ≤ gain z w y := by
  have p := a.trans_le b
  unfold gain
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul a.ne' (by positivity),
    log_mul p.ne' (by positivity),log_exp,log_exp]
  have t : 0 ≤ 1+z+30*w := by linarith only [(abs_le.mp h.size).1,h.pos]
  linarith only [mul_le_mul_of_nonneg_left (log_le_log a b) t]

lemma half_charge (h : Tilt z w) : gain z w (1/2) ≤ 1 - charge z w (1/2) := by
  have e := h.deficit (by norm_num : (0:ℝ) < 1/2) le_rfl
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at e
  refine le_trans ?_ e
  unfold gain
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  exact mul_le_mul_of_nonpos_right (by linarith only [h.pos])
    (log_nonpos (by norm_num) (by norm_num))

theorem small (h : Tilt z w) (a : 0 < x) (b : x ≤ 1/2) (p : 0 < u) (q : u ≤ 1/2) :
    gain z w x + gain (-z) w u ≤ 1 := by
  refine (add_le_add (gain_mono h a b) (gain_mono h.flip p q)).trans ?_
  rcases cross h (by norm_num : (0:ℝ) < 1/2) le_rfl (by norm_num : (0:ℝ) < 1/2) le_rfl with v|v
  · linarith only [v,half_charge h.flip]
  linarith only [v,half_charge h]

#print axioms gain_mono
#print axioms small
end Bounds564.Profile
