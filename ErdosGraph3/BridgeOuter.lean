import ErdosGraph3.BridgeInner

/-!
# Choosing the price for regularization

Take q = 64d/log r. A first-stage host of order at least qF is large
enough relative to the red degree F to support packing. The codegree
choice k = r^65 is within range even at the smallest relevant F.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

namespace BridgeRange
variable {X r p F : ℝ} {d : ℕ} (h : BridgeRange X r d)
include h

lemma spread : 128*r^5 ≤ 64*d/log r := by
  rw [le_div_iff₀ h.lp]
  have a : 2 ≤ r^44 := by linarith only [h.large,le_self_pow₀ h.reserve (by decide : 44 ≠ 0)]
  linarith only [h.lower,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h.rp)
    (pow_pos h.rp 5).le,mul_le_mul_of_nonneg_right a (pow_pos h.rp 6).le,pow_pos h.rp 5]

lemma outer : Range X (64*d/log r) r d := by
  have x : r ≤ X := by rw [h.size]; exact le_self_pow₀ h.reserve (by decide)
  refine ⟨by linarith [h.large],by linarith [h.large],?_,?_,?_⟩
  · linarith only [h.spread,pow_le_pow_right₀ h.reserve (by decide : 2 ≤ 5)]
  · linarith only [h.entropy, h.rp]
  rw [div_mul_cancel₀ _ h.lp.ne']

lemma pairs (fn : 0 ≤ F) (far : X ≤ 3*(d:ℝ)*F) : r^5*(1+r^65) ≤ F := by
  have e : 6 ≤ r^6 := by linarith only [h.large,le_self_pow₀ h.reserve (by decide : 6 ≠ 0)]
  have u : 2*r^70 ≤ F := by
    apply le_of_mul_le_mul_left _ (pow_pos h.rp 52)
    linarith only [mul_le_mul_of_nonneg_right h.upper fn,far,h.size,
      mul_le_mul_of_nonneg_right e (pow_pos h.rp 122).le]
  linarith only [u,pow_le_pow_right₀ h.reserve (by decide : 5 ≤ 70)]

end BridgeRange

#print axioms BridgeRange.outer
#print axioms BridgeRange.pairs
end Bounds567.Packing
