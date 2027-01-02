import ErdosGraph3.StarCubicRecurrent

/-!
# Two small even degrees at the next offset-three interval

At degree 18 the sign window is empty. At degree 20
the sum must be −5 and the first three mixed traces
are severely constrained. All comparisons with square
roots use rational endpoints.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace EvenDegree

variable {s u y z t : ℝ} {a : ℤ}
lemma arithmetic18 (s0 : 0 ≤ s) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (b : (17-1)^2*s ≤ (310-s)*(s+17-6))
    (c : (17+1-6)^2*u ≤ (310-u)*(u+17))
    (p : y ≤ 2*310+4*u) (q : z ≤ 9*310+5*(2*s))
    (ht : 0 ≤ t) (tm : t^2 = 17) (o : Odd a)
    (e : |16*17^3*t*(a:ℝ) - mainOdd 17 s y z| * t ≤ 162*(310+3)) :
    False := by
  have l : 41231/10000 ≤ t := by nlinarith only [tm,ht]
  have r : t ≤ 41232/10000 := by nlinarith only [tm,ht]
  have i : s ≤ 84 := by
    by_contra! w
    linarith only [w,b,sq_nonneg (s-84)]
  have j : u ≤ 179 := by
    by_contra! w
    linarith only [w,c,sq_nonneg (u-179)]
  have f : |16*17^3*t*(a:ℝ) - mainOdd 17 s y z| ≤ 12300 := by
    have v := (mul_le_mul_of_nonneg_left l
      (abs_nonneg (16*17^3*t*(a:ℝ)-mainOdd 17 s y z))).trans e
    exact le_of_mul_le_mul_right (v.trans (by norm_num)) (by norm_num)
  rw [abs_le] at f
  unfold mainOdd at f
  have lo : -5 < (a:ℝ) := by
    apply lt_of_mul_lt_mul_left _ ht
    linarith only [f,l,s0,y0,z0]
  have hi : (a:ℝ) < -3 := by
    apply lt_of_mul_lt_mul_left _ ht
    linarith only [f,r,p,q,i,j]
  have il : -5 < a := by exact_mod_cast lo
  have iu : a < -3 := by exact_mod_cast hi
  obtain ⟨k,hk⟩ := o
  omega

lemma arithmetic20 (s0 : 0 ≤ s) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (b : (19-1)^2*s ≤ (384-s)*(s+19-6))
    (c : (19+1-6)^2*u ≤ (384-u)*(u+19))
    (p : y ≤ 2*384+4*u) (q : z ≤ 9*384+5*(2*s))
    (ht : 0 ≤ t) (tm : t^2 = 19) (o : Odd a)
    (e : |16*19^3*t*(a:ℝ) - mainOdd 19 s y z| * t ≤ 162*(384+3)) :
    a = -5 ∧ s < 3 ∧ 114*y+5*z ≤ 14000 := by
  have l : 435889/100000 ≤ t := by nlinarith only [tm,ht]
  have r : t ≤ 435890/100000 := by nlinarith only [tm,ht]
  have i : s ≤ 98 := by
    by_contra! w
    linarith only [w,b,sq_nonneg (s-98)]
  have j : u ≤ 205 := by
    by_contra! w
    linarith only [w,c,sq_nonneg (u-205)]
  have f : |16*19^3*t*(a:ℝ) - mainOdd 19 s y z| ≤ 14400 := by
    have v := (mul_le_mul_of_nonneg_left l
      (abs_nonneg (16*19^3*t*(a:ℝ)-mainOdd 19 s y z))).trans e
    exact le_of_mul_le_mul_right (v.trans (by norm_num)) (by norm_num)
  rw [abs_le] at f
  unfold mainOdd at f
  have lo : -7 < (a:ℝ) := by
    apply lt_of_mul_lt_mul_left _ ht
    linarith only [f,l,s0,y0,z0]
  have hi : (a:ℝ) < -3 := by
    apply lt_of_mul_lt_mul_left _ ht
    linarith only [f,r,p,q,i,j]
  have il : -7 < a := by exact_mod_cast lo
  have iu : a < -3 := by exact_mod_cast hi
  obtain ⟨k,hk⟩ := o
  have v : a = -5 := by omega
  rw [v,Int.cast_neg,Int.cast_ofNat] at f
  exact ⟨v,by linarith only [l,f,y0,z0],by linarith only [l,f,s0]⟩
end EvenDegree
#print axioms EvenDegree.arithmetic18
#print axioms EvenDegree.arithmetic20
end Bounds552.Cubic
