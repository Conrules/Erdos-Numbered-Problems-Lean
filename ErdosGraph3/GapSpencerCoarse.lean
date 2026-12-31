import ErdosGraph3.GapSpencerSix

/-!
# A uniform exponential lower bound

A coarser consequence valid for all positive orders
will be useful when comparing consecutive thresholds.
-/

noncomputable section
namespace RamseyGaps.Spencer
open Finset Filter Real
open scoped Classical

variable {k l m n N : ℕ} {x t y u a b : ℝ}

lemma affine (p : 0 < t) (q : 0 < a) :
    correction t ≤ 3/2 * (log a + t/a - 1) + 3 := by
  have b := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at b
  unfold correction
  linarith only [b,log_nonneg (by norm_num : (1:ℝ) ≤ 2),
    log_nonneg (show 1 ≤ 2*π by linarith only [pi_gt_three])]

lemma over (h : 14 ≤ k) : 2^((k:ℝ)/2) < (diag k:ℝ) := by
  have q : (14:ℝ) ≤ k := by exact_mod_cast h
  have p : 0 < (k:ℝ) := by linarith
  have w := affine p (show (0:ℝ) < 3 by norm_num)
  have t : 5/2 ≤ (k:ℝ)-correction k := by
    linarith only [q,w,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have g : 2/5 ≤ √2/exp 1 := by
    rw [le_div_iff₀ (exp_pos 1)]
    have z : (6:ℝ)/5 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [z,exp_one_lt_three]
  have s := finite_bound (by omega : 3 ≤ k)
    (correction_ge (show (6:ℝ) ≤ k by linarith)) le_rfl
  have l := mul_le_mul g t (by norm_num) (by positivity)
  unfold scale at s
  linarith only [s,mul_le_mul_of_nonneg_right l (show 0 ≤ (2:ℝ)^((k:ℝ)/2) by positivity)]

theorem all_orders (h : 1 ≤ k) : 2^((k:ℝ)/2) ≤ 16*(diag k:ℝ) := by
  have u : (k:ℝ) ≤ diag k := by exact_mod_cast trivial_size h
  rcases le_or_gt 14 k with r|r
  · linarith only [over r,Nat.cast_nonneg (α := ℝ) (diag k)]
  rcases le_or_gt 8 k with i|i
  · have j : (8:ℝ) ≤ k := by exact_mod_cast i
    have p : (k:ℝ) ≤ 14 := by exact_mod_cast r.le
    refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (k:ℝ)/2 ≤ (↑(7:ℕ):ℝ) by push_cast;linarith)).trans ?_
    rw [rpow_natCast]
    linarith
  have j : (1:ℝ) ≤ k := by exact_mod_cast h
  have p : (k:ℝ) ≤ 8 := by exact_mod_cast i.le
  refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (k:ℝ)/2 ≤ (↑(4:ℕ):ℝ) by push_cast;linarith)).trans ?_
  rw [rpow_natCast]
  linarith
#print axioms affine
#print axioms over
#print axioms all_orders
end RamseyGaps.Spencer
