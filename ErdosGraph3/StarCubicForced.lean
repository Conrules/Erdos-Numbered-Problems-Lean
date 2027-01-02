import ErdosGraph3.StarCubicTwenty

/-!
# The sign after shifting the principal direction to four

At degree twenty the cubic trace bounds fix the shifted
sign sum to −4 in any such common eigenbasis.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U B : Matrix V V ℝ} {f : V → ℝ} {c t : ℝ}

theorem forced {a : ℤ} {b : ℝ} (p : 0 ≤ t) (e : t^2 = 19)
    (l : -1920000 ≤ b) (r : b ≤ -1890000)
    (w : |16*19^3*t*(a:ℝ)-b| * t ≤ 54*(384*3)) :
    a = -4 := by
  have i : 4 ≤ t := by nlinarith only [e,p]
  have j : t ≤ 9/2 := by nlinarith only [e,p]
  have x : |16*19^3*t*(a:ℝ)-b| ≤ 16000 := by
    have v := (mul_le_mul_of_nonneg_left i (abs_nonneg (16*19^3*t*(a:ℝ)-b))).trans w
    exact le_of_mul_le_mul_right (v.trans (by norm_num)) (by norm_num)
  rw [abs_le] at x
  have u : -5 < (a:ℝ) := by
    apply lt_of_mul_lt_mul_left _ p
    linarith only [l,i,x]
  have v : (a:ℝ) < -3 := by
    apply lt_of_mul_lt_mul_left _ p
    linarith only [r,j,x]
  have b₁ : -5 < a := by exact_mod_cast u
  have b₂ : a < -3 := by exact_mod_cast v
  omega

theorem sum_sign (h : Near G 19 3) (v : c*(Fintype.card V:ℝ) = -16)
    (a : Acts (shift G c) U f) (b : Acts (M (gap G)) U (fun j => 19-(f j)^2))
    (u : U * star U = 1) (w : star U * U = 1) :
    ∑ i, sign (f i) = -4 := by
  let g := fun j => 19-(f j)^2
  have sz : Fintype.card V = 384 := h.size
  obtain ⟨z,y⟩ := EvenDegree.degree20 h
  let t := √(19:ℝ)
  have p : 0 ≤ t := sqrt_nonneg _
  have e : t^2 = 19 := sq_sqrt (by norm_num)
  have bound (i : V) : |g i| ≤ 3 := by
    simpa only [Nat.cast_ofNat] using radius h.missing (column_ne w i) (b i)
  have r : |16*19^3*t*((∑ i, sign (f i):ℤ):ℝ) - mixed 19 (shift G c) (M (gap G))| * t ≤
      54*(M (gap G) * M (gap G)).trace := by
    rw [Int.cast_sum,mixed_eq a b u w,(b.mul b).trace u w,mul_sum,← sum_sub_distrib]
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) p).trans
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have k : (f i)^2 = 19 - g i := by unfold g; ring
    simpa only [g,pow_two] using fine_sign (by norm_num) p e k (bound i)
  rw [h.missing_two,sz,Nat.cast_ofNat,Nat.cast_ofNat] at r
  apply forced p e _ _ r
  all_goals
    rw [mixed,shift_trace,h.shift_one,h.shift_two,shift_three h,v,← first,
      h.three_first (by decide),z,← second]
    push_cast
    linarith only [second_nonneg G,(third_bound h).1,y]
end Lift
#print axioms Lift.forced
#print axioms Lift.sum_sign
end Bounds552.Cubic
