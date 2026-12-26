import ErdosGraph3.RadoActivity

/-!
# A log-sum inequality for positive finite weights

The tangent bound for the natural logarithm suffices. The two
weight functions need not be probability distributions.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real

theorem compare_term {w q Z Q : ℝ} (hw : 0 < w) (hq : 0 < q) (hZ : 0 < Z) (hQ : 0 < Q) :
    w * log Z + w ≤ w * log Q + w * (log w - log q) + (Z/Q)*q := by
  have b := Real.log_le_sub_one_of_pos (show 0 < ((Z/Q)*q)/w by positivity)
  rw [log_div (by positivity) hw.ne',log_mul (by positivity) hq.ne',
    log_div hZ.ne' hQ.ne'] at b
  have p := mul_le_mul_of_nonneg_right b hw.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hw.ne'] at p
  linarith only [p]

theorem compare_sum {ι : Type*} (S : Finset ι) (w q : ι → ℝ) {Z Q : ℝ}
    (hw : ∀ i ∈ S, 0 < w i) (hq : ∀ i ∈ S, 0 < q i)
    (hZ : 0 < Z) (hQ : 0 < Q) (sw : ∑ i ∈ S, w i = Z) (sq : ∑ i ∈ S, q i = Q) :
    Z * log Z ≤ Z * log Q + ∑ i ∈ S, w i * (log (w i) - log (q i)) := by
  have r := sum_le_sum (s := S) fun i hi => compare_term (hw i hi) (hq i hi) hZ hQ
  rw [sum_add_distrib,← sum_mul,sw,sum_add_distrib,sum_add_distrib,← sum_mul,sw,
    ← mul_sum,sq,div_mul_cancel₀ _ hQ.ne'] at r
  linarith only [r]

theorem log_one_add_lower {t : ℝ} (ht : 0 ≤ t) : t ≤ (1+t)*log (1+t) := by
  have ht' : 0 < 1+t := by positivity
  have a := log_le_sub_one_of_pos (inv_pos.mpr ht')
  rw [log_inv] at a
  have b := mul_le_mul_of_nonneg_left a ht'.le
  rw [mul_sub,mul_inv_cancel₀ ht'.ne'] at b
  linarith only [b]

theorem tangent {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    (1+log y)*z ≤ z * log z + y := by
  have a := log_le_sub_one_of_pos (div_pos hy hz)
  rw [log_div hy.ne' hz.ne'] at a
  have b := mul_le_mul_of_nonneg_right a hz.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hz.ne'] at b
  linarith only [b]

#print axioms compare_sum
end Bounds112.HardCore
