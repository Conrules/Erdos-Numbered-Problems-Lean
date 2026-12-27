import ErdosGraph3.OddSharpSample

/-!
# A rational decay with no first-order loss in the cost

Take p = (2D−1)/(2D+1). Then log p ≤ −1/D whereas the multiplier
on the cost is exactly (2/D)/(1−1/(4D²)). We work with D ≥ 120.
-/

namespace Bounds609.Sharp
open Real
noncomputable section

def ratio (D : ℝ) := (2*D-1)/(2*D+1)

variable {D : ℝ} {k N L a T : ℕ}

theorem ratio_bounds (hD : 120 ≤ D) : 0 < ratio D ∧ ratio D ≤ 1 := by
  unfold ratio
  have h : 0 < 2*D+1 := by linarith
  exact ⟨div_pos (by linarith) h,(div_le_one h).mpr (by linarith)⟩

theorem ratio_log (hD : 120 ≤ D) : log (ratio D) ≤ -(1/D) := by
  have h : 0 < D := by linarith
  have hs : 0 < 2*D-1 := by linarith
  have he : ratio D = (1+2/(2*D-1))⁻¹ := by
    rw [ratio,← one_div]
    field_simp
    ring
  rw [he,log_inv,neg_le_neg_iff]
  refine le_trans ?_ (le_log_one_add_of_nonneg (by positivity))
  rw [le_div_iff₀ (by positivity)]
  have hq : 0 < D * 2 - 1 := by linarith
  field_simp
  linarith

theorem ratio_beta (hD : 120 ≤ D) :
    (1-ratio D^2)/ratio D ≤ (2*57600/57599)/D := by
  have h : 0 < D := by linarith
  have hs : 0 < 2*D-1 := by linarith
  rw [div_le_div_iff₀ (ratio_bounds hD).1 h]
  unfold ratio
  field_simp
  nlinarith [sq_nonneg (D-120)]

theorem ratio_tail (hk : 12 ≤ k) (hN : N = 2^k+1) (hl : L = 2^a * N)
    (hD : 120 ≤ D) (ht : 0.6932 * D * ((k:ℝ)+a+6) ≤ T) :
    2 * ratio D^(2*T) * (L:ℝ)^2 ≤ 1/2048 := by
  have h : 0 < D := by linarith
  have hn : (0:ℝ) < N := by rw [hN]; positivity
  have hp := (ratio_bounds hD).1
  have hv : (L:ℝ) = 2^a * (N:ℝ) := by rw [hl]; push_cast; rfl
  have hw : 0 < (L:ℝ) := by rw [hv]; positivity
  have he : log (L:ℝ) ≤ 0.6932 * ((k:ℝ)+a) := by
    rw [hv,log_mul (by positivity) hn.ne',log_pow]
    nlinarith [log_order hk hN,log_two_lt_d9]
  have hs : 0.6932 * ((k:ℝ)+a+6) ≤ T/D := by
    rw [le_div_iff₀ h]
    linarith only [ht]
  have hx : (2:ℝ)^12 * ratio D^(2*T) * (L:ℝ)^2 ≤ 1 := by
    rw [← Real.log_le_log_iff (by positivity) (by norm_num),log_one,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    have hu := mul_le_mul_of_nonneg_left (ratio_log hD) (Nat.cast_nonneg (α := ℝ) T)
    rw [mul_neg,mul_one_div] at hu
    linarith only [hu,hs,he,log_two_lt_d9]
  linarith

#print axioms ratio_tail
#print axioms ratio_beta
end
end Bounds609.Sharp
