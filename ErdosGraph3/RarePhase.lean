import ErdosGraph3.RareCut

/-!
# Balancing the two partner regimes

The price q determines the transition from the entire host to a single
neighbourhood. The partner threshold β satisfies β² = q⁵, large enough
to host the exceptional vertices separately. In the other regime we need
1024 d² β q³ ≤ X³. Squaring this last condition accounts for q^11.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical


structure Phase (X r q β : ℝ) (d : ℕ) : Prop where
  size : X = r^128
  huge : 2^40 ≤ r
  lower : r^50 ≤ (d:ℝ)
  upper : (d:ℝ) ≤ r^53
  price : 8192*(d:ℝ) = q*log r
  qlo : r^49 ≤ q
  qhi : q ≤ r^54
  bp : 0 < β
  square : q^5 = β^2
  short : β ≤ X

/-- The partner threshold here may come from a different degree parameter. -/
def SparseCost (X q β : ℝ) (d : ℕ) := 1024*(d:ℝ)^2*β*q^3 ≤ X^3

namespace Phase
variable {X r q β n D L : ℝ} {d t : ℕ} (h : Phase X r q β d)
include h

lemma one : 1 ≤ r := by linarith only [h.huge]
lemma rp : 0 < r := by linarith only [h.one]
lemma xp : 0 < X := by rw [h.size]; exact pow_pos h.rp _
lemma dp : 0 < (d:ℝ) := (pow_pos h.rp 50).trans_le h.lower
lemma qp : 0 < q := (pow_pos h.rp 49).trans_le h.qlo
lemma lp : 0 < log r := log_pos (by linarith [h.huge])

lemma pow_le {j k : ℕ} (a : j < k) :
    2^40 * r^j ≤ r^k := by
  calc
    _ ≤ r*r^j := mul_le_mul_of_nonneg_right h.huge (pow_pos h.rp _).le
    _ = r^(j+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ h.one a

lemma enough : 2*r^120 ≤ β := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) h.bp.le
  linarith only [h.square,pow_le_pow_left₀ (pow_pos h.rp 49).le h.qlo 5,
    h.pow_le (by decide : 240 < 245),pow_pos h.rp 240]

lemma upper_order : 8*r^120 ≤ X := by
  linarith only [h.size,h.pow_le (by decide : 120 < 128),pow_pos h.rp 120]

lemma entropy : 48*log X ≤ r := by
  rw [h.size]
  exact reserve_entropy (by decide) (by norm_num; linarith only [h.huge])

lemma log_bound : 1 ≤ 24*log X := by
  rw [h.size,log_pow]
  norm_num
  have u := log_le_sub_one_of_pos (inv_pos.mpr h.rp)
  rw [log_inv] at u
  have a : r⁻¹ ≤ (2:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num)
      (by linarith [h.huge] : 2 ≤ r)
  linarith

end Phase

#print axioms Phase.enough
#print axioms Phase.entropy
#print axioms Phase.log_bound
end Bounds567.Packing.Rare
