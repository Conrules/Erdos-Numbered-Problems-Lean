import ErdosGraph3.RareFirst

/-!
# A small target in one red neighbourhood

An outer degree F above β/q has F² ≥ q³. Even after two halvings the
subset supports packing of r^64 vertices by the earlier moment theorem.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

namespace Phase
variable {X r q β n D L : ℝ} {d t : ℕ} (h : Phase X r q β d)
include h

lemma neighbourhood {F : ℝ} (fp : 0 < F) (large : β ≤ q*F) :
    q^3 ≤ F^2 ∧ r^73 ≤ F := by
  have qp := h.qp
  have u : q^3 ≤ F^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos qp 2)
    linarith only [h.square,pow_le_pow_left₀ h.bp.le large 2]
  refine ⟨u,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) fp.le
  linarith only [u,pow_le_pow_left₀ (pow_pos h.rp 49).le h.qlo 3,
    pow_le_pow_right₀ h.one (by decide : 146 ≤ 147)]

lemma local_limit {F : ℝ} (fp : 0 < F) (large : β ≤ q*F)
    (sq : F*L^2 ≤ 36*(q*F)) : q*L ≤ 6*F := by
  have u : L^2 ≤ 36*q := by
    apply le_of_mul_le_mul_left _ fp
    linarith only [sq]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg q),(h.neighbourhood fp large).1]

lemma range : Range X (q/4) r d := by
  refine ⟨?_,by linarith [h.huge],?_,?_,?_⟩
  · linarith only [h.upper_order,one_le_pow₀ h.one (n := 120)]
  · linarith only [h.qlo,h.pow_le (by decide : 2 < 49),pow_pos h.rp 2]
  · linarith only [h.entropy,h.rp]
  linarith only [h.price,h.dp]

lemma allowance (large : r^73 ≤ 4*n) :
    64*r^5 ≤ q/4 ∧ q/4*r^5*(1+1) ≤ n ∧ 4*r^64*r ≤ n := by
  refine ⟨?_,?_,?_⟩
  · linarith only [h.qlo,h.pow_le (by decide : 5 < 49),pow_pos h.rp 5]
  · linarith only [large,h.pow_le (by decide : 59 < 73),pow_pos h.rp 59,
      mul_le_mul_of_nonneg_right h.qhi (pow_pos h.rp 5).le]
  linarith only [large,h.pow_le (by decide : 65 < 73),pow_pos h.rp 65]

end Phase

#print axioms Phase.neighbourhood
#print axioms Phase.local_limit
#print axioms Phase.range
#print axioms Phase.allowance
end Bounds567.Packing.Rare
