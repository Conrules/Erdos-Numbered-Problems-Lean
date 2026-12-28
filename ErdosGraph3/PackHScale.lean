import ErdosGraph3.PackPairs

/-!
# Two scales in the H₅ argument

A maximum degree of X/p is small enough in the first set. Above that
threshold the square moment forces maximum degree at most 4D/p in a
set of order at least D/2. Both applications have the same p and r.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

structure HScale (X p r m : ℝ) (d : ℕ) : Prop extends Range X p r d where
  gap : 16*r^10 ≤ p
  power : p^5 ≤ X^2
  volume : m*r^6 ≤ X

namespace HScale
variable {X p r m D L k : ℝ} {d : ℕ} (h : HScale X p r m d)
include h

lemma xp : 0 < X := by linarith [h.large]

lemma spread : 64*r^5 ≤ p := by
  have a : 64 ≤ r^5 := h.reserve.trans (le_self_pow₀ (by linarith [h.reserve]) (by decide))
  nlinarith only [a,h.gap,show 0 ≤ r^5 by have := h.toRange.rp; positivity]

lemma few : 12*m ≤ X := by
  have v : 12 ≤ r^6 := le_trans (by linarith [h.reserve] : 12 ≤ r)
    (le_self_pow₀ (by linarith [h.reserve]) (by decide))
  by_cases pos : 0 ≤ m
  · linarith only [mul_le_mul_of_nonneg_left v pos,h.volume]
  linarith [h.xp]

lemma tail (dn : 0 ≤ D) (bound : k*X ≤ 6*D*m) : k*r^6 ≤ 6*D := by
  apply le_of_mul_le_mul_right _ h.xp
  have rp := h.toRange.rp
  linarith only [mul_le_mul_of_nonneg_right bound (pow_pos rp 6).le,
    mul_le_mul_of_nonneg_left h.volume dn]

lemma space (dn : 0 ≤ D) (kn : 0 ≤ k) (bound : k*X ≤ 6*D*m) : 8*k*r ≤ D := by
  have e : 48*r ≤ r^6 := by
    have rp := h.toRange.rp
    have a : 48 ≤ r^5 := le_trans (by linarith [h.reserve] : 48 ≤ r)
      (le_self_pow₀ (by linarith [h.reserve]) (by decide))
    linarith only [mul_le_mul_of_nonneg_right a rp.le]
  linarith only [h.tail dn bound,mul_le_mul_of_nonneg_left e kn]

lemma first_pairs (dn : 0 ≤ D) (kn : 2 ≤ k) (bound : k*X ≤ 6*D*m)
    (low : p*D ≤ X) : 2*(p*r^5*(1+k)) ≤ X := by
  have rp := h.toRange.rp
  have pp := h.toRange.pp
  have e : 2*(1+k) ≤ k*r/6 := by nlinarith [h.reserve]
  linarith only [mul_le_mul_of_nonneg_left e (mul_pos pp (pow_pos rp 5)).le,
    mul_le_mul_of_nonneg_left (h.tail dn bound) pp.le,low]

lemma large_host : 4*p^2*r^5 ≤ X := by
  have pp := h.toRange.pp
  have e : (4*p^2*r^5)^2 ≤ X^2 := by
    linarith only [mul_le_mul_of_nonneg_left h.gap (pow_pos pp 4).le,h.power]
  nlinarith only [e,h.xp]

lemma second_pairs (high : X ≤ p*D) : 2*(p*r^5*(1+1)) ≤ D := by
  apply le_of_mul_le_mul_left _ h.toRange.pp
  linarith only [h.large_host,high]

lemma second_degree (dp : 0 < D) (high : X ≤ p*D) (small : D*L^2 ≤ 12*X) :
    p*L ≤ 4*D := by
  have pp := h.toRange.pp
  have a : L^2 ≤ 12*p := by
    apply le_of_mul_le_mul_left _ dp
    linarith only [high,small]
  have b : p^3 ≤ D^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos pp 2)
    linarith only [h.power,pow_le_pow_left₀ h.xp.le high 2]
  have c : (p*L)^2 ≤ (4*D)^2 := by
    linarith only [mul_le_mul_of_nonneg_left a (pow_pos pp 2).le,b,sq_nonneg D]
  nlinarith only [dp,c]

end HScale

#print axioms HScale.first_pairs
#print axioms HScale.second_degree
end Bounds567.Packing
