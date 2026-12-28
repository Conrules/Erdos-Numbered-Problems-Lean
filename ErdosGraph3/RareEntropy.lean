import ErdosGraph3.RareParameters

/-!
# Using the first stage on small and large sets

The same estimates work on the entire retained set or on the partners
of a vertex, even allowing order r^120 in the latter case. We only need
control of global book loads on the sites, and a local degree bound.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

namespace Phase
variable {X r q β n D L : ℝ} {d t : ℕ} (h : Phase X r q β d)
include h

lemma first_limit (dn : 0 ≤ D) (cap : q*D ≤ X) : D ≤ r^80 := by
  apply le_of_mul_le_mul_left _ (pow_pos h.rp 49)
  linarith only [mul_le_mul_of_nonneg_right h.qlo dn,cap,h.size,
    pow_le_pow_right₀ h.one (by decide : 128 ≤ 129)]

lemma slack (sz : r^120 ≤ n) (dp : 0 < D) (cap : q*D ≤ 8*n) (upper : D ≤ r^80) :
    Clipped.Slack n D (4*r^64) r (24*log X) d := by
  have rp := h.rp
  have np := (pow_pos rp 120).trans_le sz
  refine ⟨np,dp,by linarith [h.huge],h.log_bound,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right cap h.lp.le,
      congrArg (fun u => u * D) h.price]
  · linarith only [mul_le_mul_of_nonneg_right h.upper (pow_pos rp 66).le,
      h.pow_le (by decide : 119 < 120),pow_pos rp 119,sz]
  have e := mul_le_mul h.upper (show 24*log X ≤ r by linarith only [h.entropy,h.rp])
    (show 0 ≤ 24*log X by linarith [h.log_bound]) (pow_pos rp 53).le
  have u := mul_le_mul e (pow_le_pow_left₀ dp.le upper 2) (sq_nonneg D)
    (by positivity)
  linarith only [mul_le_mul_of_nonneg_right u (pow_pos rp 6).le,
    h.pow_le (by decide : 220 < 240),pow_le_pow_left₀ (pow_pos rp 120).le sz 2,pow_pos rp 220]

lemma entropy_margin (sz : r^120 ≤ n) (dp : 0 < D) (cap : q*D ≤ 8*n)
    (upper : q*D ≤ X) (order : (t:ℝ) ≤ r^80) :
    Clipped.Margin n D (4*r^64) r (24*log X) d t := by
  have rp := h.rp
  have up := h.first_limit dp.le upper
  apply (h.slack sz dp cap up).margin
  · have e := mul_le_mul (show 24*log X ≤ r by linarith only [h.entropy,h.rp]) up dp.le rp.le
    linarith only [mul_le_mul_of_nonneg_right e (pow_pos rp 3).le,
      h.pow_le (by decide : 84 < 120),sz,pow_pos rp 84]
  · linarith only [mul_le_mul_of_nonneg_right order rp.le,h.pow_le (by decide : 81 < 120),
      sz,pow_pos rp 81]
  have tx : (t:ℝ) ≤ X := order.trans (by rw [h.size]; exact pow_le_pow_right₀ h.one (by decide))
  have u : 1+(t:ℝ) ≤ X^2 := by nlinarith [h.upper_order,one_le_pow₀ h.one (n := 120)]
  rw [show 24*log X/8 = log (X^3) by rw [Real.log_pow]; norm_num; ring,
    Real.exp_log (pow_pos h.xp 3)]
  exact (mul_le_mul tx u (by positivity) h.xp.le).trans_eq (by ring)

end Phase

#print axioms Phase.first_limit
#print axioms Phase.slack
#print axioms Phase.entropy_margin
end Bounds567.Packing.Rare
