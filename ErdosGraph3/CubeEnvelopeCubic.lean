import ErdosGraph3.CubeEnvelopeRound

/-!
# An explicit cubic correction above one half

With x = p−1/2 the limiting minimum is at most 2x² + Cx³.
The constant C below is the maximum of the correction ratio
in the interpolated construction. No optimality for the
underlying extremal problem is asserted.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Envelope

open Bounds86.Chroma Bounds86.Shape

variable {m d r : ℕ} {x y s : ℝ}

def constant := (68+28*Real.sqrt 7)/27

theorem polynomial (z : ℝ) :
    constant*z^3 - ((1/2+z)^2-1/2) =
    (z + 1 - Real.sqrt 7 / 2)^2 * (constant*z + (11 + 4 * Real.sqrt 7) / 9) := by
  unfold constant
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  linear_combination (28/27*z^2+23/27*z+5/36-(7*z/27+1/9)*Real.sqrt 7) * e

theorem correction (hz : 0 ≤ x) :
    (1/2+x)^2-1/2 ≤ constant*x^3 := by
  rw [← sub_nonneg,polynomial]
  unfold constant
  positivity

theorem choose (h : 0 < x) (u : x ≤ 1/2) :
    ∃ r : ℕ, 1/4 ≤ 2^r*x ∧ 2^r*x ≤ 1/2 := by
  have e : 1 ≤ (1/2)/x := (le_div_iff₀ h).mpr (by simpa using u)
  obtain ⟨r,a,b⟩ := exists_nat_pow_near e (show (1:ℝ) < 2 by norm_num)
  refine ⟨r,?_,(le_div_iff₀ h).mp a⟩
  rw [pow_succ] at b
  linarith only [(div_lt_iff₀ h).mp b]

theorem cubic (h : 0 ≤ x) (u : x ≤ 1/2) :
    profile (1/2+x) ≤ 2*x^2 + constant*x^3 := by
  rcases h.eq_or_lt with rfl|e
  · rw [add_zero,Critical.at_half]
    norm_num
  obtain ⟨r,a,b⟩ := choose e u
  apply (dyadic (r := r) rfl a b).trans
  refine add_le_add le_rfl ?_
  apply (div_le_iff₀ (by positivity)).mpr
  have t := correction (mul_nonneg (by positivity : (0:ℝ) ≤ 2^r) e.le)
  rw [mul_pow] at t
  linarith only [t]

theorem twice : Scale.coefficient ≤ 2 := by
  by_contra! h
  have z : 0 < constant := by unfold constant; positivity
  obtain ⟨x,a,b⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2)
    (div_pos (sub_pos.mpr h) z))
  obtain ⟨e,k⟩ := lt_min_iff.mp b
  have l := Scale.floor (by linarith : 1/2 ≤ 1/2+x) (by linarith only [e])
  rw [add_sub_cancel_left] at l
  have w := mul_lt_mul_of_pos_right ((lt_div_iff₀ z).mp k) (pow_pos a 2)
  linarith only [l,w,cubic a.le e.le]

end Envelope

#print axioms Envelope.polynomial
#print axioms Envelope.choose
#print axioms Envelope.cubic
#print axioms Envelope.twice
end Bounds86
