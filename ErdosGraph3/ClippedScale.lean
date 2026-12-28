import ErdosGraph3.ClippedRisk
import ErdosGraph3.OverlapReserve

/-!
# The power window for the entropy argument

Use the same 128th root reserve for the ambient host and its large
subsets. The feature of this regime is that adjacent codegrees cost
only order r^64 and the entropy drift is affordable up to dD of order
X log r.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical


structure Scale (X r : ℝ) (d : ℕ) : Prop where
  size : X = r^128
  huge : 2^40 ≤ r
  lower : r^50 ≤ (d:ℝ)
  upper : (d:ℝ) ≤ r^53
  top : 16384^3*(d:ℝ)^5 ≤ X^2*(log r)^3

namespace Scale
variable {X r n D : ℝ} {d t : ℕ} (s : Scale X r d)
include s

lemma one : 1 ≤ r := by linarith [s.huge]
lemma rp : 0 < r := by linarith [s.one]
lemma xp : 0 < X := by rw [s.size]; exact pow_pos s.rp 128
lemma dp : 0 < (d:ℝ) := (pow_pos s.rp 50).trans_le s.lower
lemma logp : 0 < log r := log_pos (by linarith [s.huge])
lemma big : 4 ≤ X := by
  rw [s.size]
  linarith only [s.huge,le_self_pow₀ s.one (by decide : 128 ≠ 0)]

lemma entropy : 24*log X ≤ r := by
  have a : 48*log X ≤ r := by
    rw [s.size]
    exact reserve_entropy (by decide) (by norm_num; linarith only [s.huge])
  linarith only [a,s.rp]

lemma ap : 1 ≤ 24*log X := by
  have e := log_le_sub_one_of_pos (inv_pos.mpr s.xp)
  rw [log_inv] at e
  have u : X⁻¹ ≤ (4:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) s.big
  linarith

lemma degree (dn : 0 ≤ D) (thin : 2048*d*D ≤ X*log r) : D ≤ r^80 := by
  apply le_of_mul_le_mul_left _ (pow_pos s.rp 50)
  have u := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos s.rp) s.xp.le
  rw [s.size] at u thin
  linarith only [thin,u,mul_le_mul_of_nonneg_right s.lower dn,
    pow_le_pow_right₀ s.one (by decide : 129 ≤ 130),
    pow_pos s.rp 128,pow_pos s.rp 130]

lemma dense (thick : X*log r ≤ 2048*d*D) : 108*(d:ℝ)^2*X ≤ D^3 := by
  have dp := s.dp
  have u := pow_le_pow_left₀ (mul_pos s.xp s.logp).le thick 3
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2048^3*(d:ℝ)^3)
  linarith only [u,mul_le_mul_of_nonneg_right s.top s.xp.le,
    mul_pos (pow_pos dp 5) s.xp]

end Scale

#print axioms Scale.entropy
#print axioms Scale.degree
#print axioms Scale.dense
end Bounds567.Packing.Clipped
