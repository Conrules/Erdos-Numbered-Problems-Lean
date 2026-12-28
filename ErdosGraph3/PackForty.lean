import ErdosGraph3.PackHScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Removing the large-order cutoff

Use r = N^(1/40). Below 2^14 the desired logarithmic degeneracy range
is already covered by the ordinary greedy result. Above that point r
covers the simultaneous tests in the weighted embedding.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {r X m : ℝ} {d : ℕ}

lemma log_two : log 2 ≤ (5:ℝ)/6 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)
  have g := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
  have e := log_mul (by norm_num : (4:ℝ)/3 ≠ 0) (by norm_num : (3:ℝ)/2 ≠ 0)
  rw [show (4:ℝ)/3 * (3/2) = 2 by norm_num] at e
  linarith

lemma forty_small (one : 1 ≤ r) (sm : r ≤ 16384)
    (hd : 64*(d:ℝ) ≤ r^16 * log r) : 2916*(d:ℝ)^5 ≤ (r^40)^2 := by
  have rp : 0 < r := by linarith
  have e := log_le_log rp (show r ≤ 2^14 by norm_num; exact sm)
  rw [log_pow] at e
  norm_num at e
  have lg : log r ≤ 12 := by linarith [log_two]
  have b : 5*(d:ℝ) ≤ r^16 := by
    linarith only [mul_le_mul_of_nonneg_left lg (pow_pos rp 16).le,hd,Nat.cast_nonneg (α := ℝ) d]
  have f := pow_le_pow_left₀ (by positivity) b 5
  linarith only [f,show 0 ≤ (d:ℝ)^5 by positivity]

lemma forty_entropy (large : 16384 ≤ r) : 24*log (r^40) ≤ r := by
  have rp : 0 < r := by linarith
  have u := log_le_sub_one_of_pos (div_pos rp (by norm_num : (0:ℝ) < 2^11))
  rw [log_div rp.ne' (by norm_num),log_pow] at u
  rw [log_pow]
  norm_num at u ⊢
  linarith [log_two]

lemma forty_scale (large : 16384 ≤ r) (edges : m ≤ r^34)
    (hd : 64*(d:ℝ) ≤ r^16 * log r) : HScale (r^40) (r^16) r m d := by
  have rp : 0 < r := by linarith
  have one : 1 ≤ r := by linarith
  have high : 2 ≤ r^40 := by linarith [le_self_pow₀ one (by decide : 40 ≠ 0)]
  have dense : 128*r^2 ≤ r^16 := by
    have a : 128 ≤ r^14 := by linarith [le_self_pow₀ one (by decide : 14 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right a (pow_pos rp 2).le]
  have gap : 16*r^10 ≤ r^16 := by
    have a : 16 ≤ r^6 := by linarith [le_self_pow₀ one (by decide : 6 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right a (pow_pos rp 10).le]
  refine ⟨⟨high,by linarith,dense,forty_entropy large,hd⟩,gap,le_of_eq (by ring),?_⟩
  exact (mul_le_mul_of_nonneg_right edges (pow_pos rp 6).le).trans_eq (by ring)

lemma root_forty (one : 1 ≤ X) :
    ∃ r : ℝ, 1 ≤ r ∧ X = r^40 ∧ X^((2:ℝ)/5) = r^16 ∧ X^((17:ℝ)/20) = r^34 := by
  have xp : 0 < X := by linarith
  refine ⟨X^((1:ℝ)/40),Real.one_le_rpow one (by norm_num),?_,?_,?_⟩
  all_goals rw [← Real.rpow_mul_natCast xp.le]; norm_num

#print axioms forty_small
#print axioms forty_scale
#print axioms root_forty
end Bounds567.Packing
