import ErdosGraph3.OverlapEmbed

/-!
# Conditions for the neighbourhood of a high-degree vertex

The parameter p bounds the square root of the degeneracy. With N
vertices, the second-stage host has order at least N/(6p²), maximum
red degree at most 6p and codegrees at most one. Its tests can operate
up to p⁵ of order N log r, for a polynomial reserve r.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical


structure LocalScale (X p r K : ℝ) (d : ℕ) : Prop where
  large : 4 ≤ X
  base : 1 ≤ p
  degree : (d:ℝ) ≤ p^2
  reserve : 1 ≤ r
  entropy : 48*log X ≤ r
  space : 1536*p^4*r^4 ≤ X
  point : 288*p^5 ≤ X*log r
  shared : 1990656*p^5*r^2*K ≤ X^2

namespace LocalScale
variable {X p r K n : ℝ} {d t : ℕ} (h : LocalScale X p r K d)
include h

lemma pp : 0 < p := one_pos.trans_le h.base
lemma rp : 0 < r := one_pos.trans_le h.reserve
lemma xp : 0 < X := by linarith [h.large]

lemma ap : 1 ≤ 48*log X := by
  have e := log_le_sub_one_of_pos (inv_pos.mpr h.xp)
  rw [log_inv] at e
  have u : X⁻¹ ≤ (4:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h.large
  linarith

lemma within (b : X ≤ 6*p^2*n) : 256*p^2*r^4 ≤ n := by
  apply le_of_mul_le_mul_left _ (pow_pos h.pp 2)
  linarith only [h.space,b]

lemma wide (b : X ≤ 6*p^2*n) : 4*r ≤ n ∧ r*(6*p)^2 ≤ n*2 := by
  have u : 1 ≤ p^2 := one_le_pow₀ h.base
  have l : r ≤ r^4 := le_self_pow₀ h.reserve (by decide)
  have rp := h.rp
  have e := mul_le_mul_of_nonneg_right u rp.le
  constructor <;> linarith only [h.within b,e,mul_le_mul_of_nonneg_left l (sq_nonneg p),rp]

lemma step (b : X ≤ 6*p^2*n) : 16*(48*log X)*r^2*(6*p) ≤ n := by
  have pp := h.pp
  have rp := h.rp
  have u : p*r^3 ≤ p^2*r^4 := mul_le_mul
    (le_self_pow₀ h.base (by decide)) (pow_le_pow_right₀ h.reserve (by decide))
    (by positivity) (by positivity)
  linarith only [h.within b,u,mul_le_mul_of_nonneg_left h.entropy
    (by positivity : 0 ≤ p*r^2),show 0 ≤ p*r^3 by positivity]

lemma risk (b : X ≤ 6*p^2*n) : 128*d*(48*log X)*r^3*2 ≤ n := by
  have rp := h.rp
  have u := mul_le_mul h.degree h.entropy (show 0 ≤ 48*log X by linarith [h.ap]) (sq_nonneg p)
  linarith only [h.within b,mul_le_mul_of_nonneg_right u (pow_pos rp 3).le]

end LocalScale

#print axioms LocalScale.wide
#print axioms LocalScale.step
#print axioms LocalScale.risk
end Bounds567.Packing
