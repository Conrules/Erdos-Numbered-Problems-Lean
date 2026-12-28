import ErdosGraph3.RareSmall

/-!
# Space for the residual core

With outer degree F above X/q and at least F/4 sites remaining, all
capacity conditions have slack. The remaining maximum degree is at
most r^64. This accounts for the two-step term in the packing theorem.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

namespace Phase
variable {X r q β n D L : ℝ} {d t : ℕ} (h : Phase X r q β d)
include h

lemma space (sz : r^74 ≤ 4*n) :
    4*r ≤ n ∧ 16*(48*log X)*r^2*(6*√q) ≤ n ∧ r*(6*√q)^2 ≤ n*2 ∧
    128*d*(48*log X)*r^3*2 ≤ n ∧
    9216*(6*√q)*r^2*((d:ℝ)*r^64) ≤ n^2 := by
  have rp := h.rp
  have qp := h.qp
  have ap : 0 < 48*log X := by linarith only [h.log_bound]
  have np : 0 < n := by linarith only [sz,pow_pos rp 74]
  have b : √q ≤ r^27 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (pow_pos rp 27).le
    rw [sq_sqrt qp.le]
    linarith only [h.qhi]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [sz,h.pow_le (by decide : 1 < 74),rp]
  · have a := mul_le_mul h.entropy b (sqrt_nonneg q) rp.le
    linarith only [sz,mul_le_mul_of_nonneg_right a (pow_pos rp 2).le,
      h.pow_le (by decide : 30 < 74),pow_pos rp 30]
  · linarith only [sz,mul_le_mul_of_nonneg_right (sq_sqrt qp.le).le rp.le,
      mul_le_mul_of_nonneg_right h.qhi rp.le,h.pow_le (by decide : 55 < 74),pow_pos rp 55]
  · have a := mul_le_mul h.upper h.entropy ap.le (pow_pos rp 53).le
    linarith only [sz,mul_le_mul_of_nonneg_right a (pow_pos rp 3).le,
      h.pow_le (by decide : 57 < 74),pow_pos rp 57]
  have a := mul_le_mul b h.upper h.dp.le (pow_pos rp 27).le
  linarith only [pow_le_pow_left₀ (pow_pos rp 74).le sz 2,
    mul_le_mul_of_nonneg_right a (pow_pos rp 66).le,h.pow_le (by decide : 146 < 148),
    pow_pos rp 146]

lemma star (sz : X ≤ 4*q*n) : r^74 ≤ 4*n ∧ q * (6*√q) ≤ 24*n := by
  have qp := h.qp
  have np := pos_of_mul_pos_right (h.xp.trans_le sz) (by positivity : 0 ≤ 4*q)
  have e : q^2 * √q ≤ X := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) h.xp.le
    rw [mul_pow,sq_sqrt qp.le]
    linarith only [h.square,pow_le_pow_left₀ h.bp.le h.short 2]
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos h.rp 54)
    linarith only [h.size,sz,mul_le_mul_of_nonneg_right h.qhi np.le]
  apply le_of_mul_le_mul_left _ qp
  linarith only [e,sz]

end Phase

#print axioms Phase.space
#print axioms Phase.star
end Bounds567.Packing.Rare
