import ErdosGraph3.BridgeOuter

/-!
# The boundary between the greedy and weighted estimates

If 8qF ≥ X, cubing and using the assumed upper bound for d⁵ yields
F³ ≥ 216 d² X. This is the overlap needed for the initial cutoff.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

namespace BridgeRange
variable {X r p F : ℝ} {d : ℕ} (h : BridgeRange X r d)
include h

lemma first (e : X ≤ 8*(64*d/log r)*F) : 216*(d:ℝ)^2*X ≤ F^3 := by
  have xp := h.xp
  have dp := h.dp
  have lp := h.lp
  have m : X*log r ≤ 512*d*F := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ lp] at e
    linarith only [e]
  have u : 216 * 512^3 * (d:ℝ)^5 ≤ X^2 * (log r)^3 := by
    linarith only [mul_le_mul_of_nonneg_right h.high (pow_pos dp 5).le,
      mul_le_mul_of_nonneg_right h.top lp.le,pow_pos dp 5]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 512^3*(d:ℝ)^3)
  linarith only [mul_le_mul_of_nonneg_right u xp.le,pow_le_pow_left₀ (mul_pos xp lp).le m 3]

theorem route : Route X (64*d/log r) (2*√(d:ℝ)) r (r^72) (r^65) d := by
  have dp := h.dp
  have p := sqrt_pos_of_pos dp
  have e := sq_sqrt dp.le
  exact ⟨h.inner p e.symm,h.outer,by nlinarith only [e],
    by linarith only [h.spread,pow_pos h.rp 5],
    fun _ _ => h.first,fun _ => h.pairs,h.enough.1,h.enough.2,
    pow_pos h.rp 72,(pow_pos h.rp 65).le⟩

end BridgeRange

#print axioms BridgeRange.first
#print axioms BridgeRange.route
end Bounds567.Packing
