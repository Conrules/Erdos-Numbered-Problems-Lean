import ErdosGraph3.RatioPascalTilt

/-!
# A numerical cutoff for a small factor

A tangent at 41/2 bounds the entropy term on the whole range
41t ≤ 2k. The numerical estimates are exact rational inequalities.
-/

noncomputable section
namespace Bounds627.Pascal
open Finset SimpleGraph Real Filter RamseyGaps Bounds627
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma log_const : log ((41:ℝ)/2) < 3.04 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have v : (2.71:ℝ)^3 ≤ exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
      (by linarith only [exp_one_gt_d9] : (2.71:ℝ) ≤ exp 1) 3
    rw [←exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have w : (1.04:ℝ) ≤ exp 0.04 := by linarith only [add_one_le_exp 0.04]
  have h := mul_le_mul v w (by norm_num) (exp_pos _).le
  rw [←exp_add,show (3:ℝ)+0.04 = 3.04 by norm_num] at h
  linarith only [h]

lemma affine (a : 0 < x) (p : 0 < y) :
    x*log (y/x) ≤ x*2.04 + 2*y/41 := by
  have t := log_le_sub_one_of_pos (by positivity : 0 < (y/x)/(41/2))
  rw [log_div (by positivity) (by positivity)] at t
  have v := mul_le_mul_of_nonneg_left t a.le
  have e : x*(y/x/(41/2)) = 2*y/41 := by field_simp
  linarith only [v,e,mul_le_mul_of_nonneg_left log_const.le a.le]

lemma price (a : 0 < x) (p : 0 < y) (q : 41*x ≤ 2*y) (w : z*x ≤ y^2) :
    (z+x)*(x/y)^2 + 2*x*log (y/x) ≤ y/2*log 2 := by
  have d : (z+x)*(x/y)^2 ≤ x * (1+(2/41)^2) := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have r := pow_le_pow_left₀ (by positivity : 0 ≤ 41*x) q 2
    linarith only [mul_le_mul_of_nonneg_left r a.le,mul_le_mul_of_nonneg_left w a.le]
  linarith only [affine a p,d,q,p,mul_le_mul_of_nonneg_left log_two_gt_d9.le p.le]
#print axioms log_const
#print axioms affine
#print axioms price
end Bounds627.Pascal
