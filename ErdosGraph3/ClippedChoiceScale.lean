import ErdosGraph3.ClippedScale

/-!
# Joining the greedy and entropy ranges

The small-order argument uses no asymptotic approximation. At the
boundary 2916 d⁵ ≤ X² one can invoke the earlier greedy theorem.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {n D k M a X r : ℝ} {d t : ℕ}

lemma find_scale (one : 1 ≤ X) (lim : 2097152^3*(d:ℝ)^5 ≤ X^2*(log X)^3) :
    2916*(d:ℝ)^5 ≤ X^2 ∨ ∃ r : ℝ, Scale X r d := by
  obtain ⟨r,rr,size⟩ := reserve_root one (by decide : 32 ≤ 128)
  have top : 16384^3*(d:ℝ)^5 ≤ X^2*(log r)^3 := by
    rw [show log X = 128*log r by rw [size,log_pow]; norm_num] at lim
    linarith only [lim]
  by_cases easy : 2916*(d:ℝ)^5 ≤ X^2
  · exact Or.inl easy
  have huge : 2^40 ≤ r := by
    by_contra! e
    have u := log_le_log (one_pos.trans_le rr) e.le
    rw [Real.log_pow] at u
    norm_num at u
    have l : log r ≤ 128 := by linarith only [u,log_two]
    have t := pow_le_pow_left₀ (log_nonneg rr) l 3
    linarith only [top,easy,mul_le_mul_of_nonneg_left t (sq_nonneg X),sq_nonneg X]
  have rp := one_pos.trans_le rr
  have dn := Nat.cast_nonneg (α := ℝ) d
  refine Or.inr ⟨r,size,huge,?_,?_,top⟩
  · have a : 2916 ≤ r^6 := by linarith only [huge,le_self_pow₀ rr (by decide : 6 ≠ 0)]
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) dn
    rw [size] at easy
    linarith only [mul_le_mul_of_nonneg_right a (pow_pos rp 250).le,easy]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (pow_pos rp 53).le
  have u := pow_le_pow_left₀ (log_nonneg rr) (show log r ≤ r by
    linarith [log_le_sub_one_of_pos rp]) 3
  rw [size] at top
  linarith only [top,mul_le_mul_of_nonneg_left u (pow_pos rp 256).le,
    pow_le_pow_right₀ rr (by decide : 259 ≤ 265),pow_nonneg dn 5]

#print axioms find_scale
end Bounds567.Packing.Clipped
