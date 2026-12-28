import ErdosGraph3.BridgeWindow

/-!
# The bounded-degree residual core

After the exceptional vertices are removed, take L = r^72 and parameter
twice the square root of d. This suffices even after the two halvings.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

namespace BridgeRange
variable {X r p F : ℝ} {d : ℕ} (h : BridgeRange X r d)
include h

lemma point (deg : (d:ℝ) = p^2) : 288*(2*p)^5 ≤ X*log r := by
  have u : 16384*p^5 ≤ X*log r := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_pos h.xp h.lp).le
    rw [mul_pow,← pow_mul,mul_comm 5,pow_mul,← deg]
    exact h.top
  linarith only [u,mul_pos h.xp h.lp]

lemma inner (pp : 0 < p) (deg : (d:ℝ) = p^2) :
    LocalScale X (2*p) r ((d:ℝ)*r^72) d := by
  have rp := h.rp
  have dp := h.dp
  have u := h.point deg
  have pt := reserve_power h.xp rp u
  have large : 4 ≤ X := by
    rw [h.size]
    linarith only [h.large,le_self_pow₀ h.reserve (by decide : 128 ≠ 0)]
  have base : 1 ≤ 2*p := by
    have a : 1 ≤ (d:ℝ) := (one_le_pow₀ h.reserve).trans h.lower
    nlinarith only [a,deg,pp]
  have kx : r^32 ≤ X := by rw [h.size]; exact pow_le_pow_right₀ h.reserve (by decide)
  have cap : (d:ℝ)*r^72*r^4 ≤ X := by
    rw [h.size]
    linarith only [mul_le_mul_of_nonneg_right h.upper (pow_pos rp 76).le]
  exact ⟨large,base,by nlinarith only [deg,sq_nonneg p],h.reserve,h.entropy,
    reserve_space h.large kx pt (by positivity),u,
    reserve_shared h.large h.xp pt (by positivity) cap⟩

lemma enough : 12*X ≤ (r^65)^2 ∧ X ≤ r^65*r^72 := by
  rw [h.size]
  have a : 12 ≤ r^2 := by linarith only [h.large,le_self_pow₀ h.reserve (by decide : 2 ≠ 0)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right a (pow_pos h.rp 128).le]
  rw [← pow_add]
  exact pow_le_pow_right₀ h.reserve (by decide)

end BridgeRange

#print axioms BridgeRange.inner
#print axioms BridgeRange.enough
end Bounds567.Packing
