import ErdosGraph3.StarCubicPolynomial
import ErdosGraph3.StarTrace

/-!
# A smaller remainder using the second moment

For m≥12 the sum of the two magnitudes in the difference
of squares is at least 26.5 m³√m. The individual error is
controlled by the square of the defect eigenvalue.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {m x z t : ℝ}

lemma careful (l : 12 ≤ m) (hz : |z| ≤ 3) :
    |140*m^3+56*m^2*z+35*m*z^2+25*z^3| ≤ 157*m^3 ∧
    13*m^3 ≤ 16*m^3+8*m^2*z+6*m*z^2+5*z^3 := by
  have p : 0 ≤ m := by linarith
  have w : |z| ≤ m/4 := by linarith
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) w 2) p
  have c := pow_le_pow_left₀ (abs_nonneg _) w 3
  rw [sq_abs] at b
  rw [← abs_pow] at c
  obtain ⟨i,j⟩ := abs_le.mp c
  obtain ⟨u,v⟩ := abs_le.mp w
  have f := mul_le_mul_of_nonneg_left u (sq_nonneg m)
  have g := mul_le_mul_of_nonneg_left v (sq_nonneg m)
  constructor
  · rw [abs_le]
    constructor <;> linarith only [p,f,g,i,j,b,mul_nonneg p (sq_nonneg z),pow_nonneg p 3]
  linarith only [f,i,mul_nonneg p (sq_nonneg z),pow_nonneg p 3]

lemma fine_sign (hm : 12 ≤ m) (ht : 0 ≤ t) (tm : t^2 = m) (e : x^2 = m-z)
    (hz : |z| ≤ 3) :
    |16*m^3*t*(sign x : ℝ) - poly m x z| * t ≤ 54*z^2 := by
  have hp : 0 < m := by linarith
  obtain ⟨b,c⟩ := careful hm hz
  have p := (show 0 ≤ 13*m^3 by positivity).trans c
  have g : |(16*m^3*t)^2 - (poly m x z)^2| ≤ 157*m^3*(9*z^2) := by
    rw [identity tm e,abs_mul,abs_pow,show |z|^4 = |z|^2*|z|^2 by ring,sq_abs]
    have q : z^2 ≤ 9 := by
      simpa only [sq_abs,show (3:ℝ)^2 = 9 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) hz 2
    exact mul_le_mul b (mul_le_mul_of_nonneg_right q (sq_nonneg _))
      (by positivity) (by positivity)
  have r : 5*t ≤ 6*|x| := by
    by_contra! w
    have i := pow_lt_pow_left₀ w (by positivity) (show (2:ℕ) ≠ 0 by decide)
    rw [mul_pow,mul_pow,sq_abs,e,tm] at i
    linarith only [i,hm,(abs_le.mp hz).2]
  have s : (21/2)*m^3*t ≤ |poly m x z| := by
    rw [poly,abs_mul,abs_of_nonneg p]
    linarith only [mul_le_mul_of_nonneg_left c (abs_nonneg x),
      mul_le_mul_of_nonneg_right r (pow_nonneg hp.le 3),
      mul_nonneg (abs_nonneg x) (pow_nonneg hp.le 3)]
  have a : |16*m^3*t*(sign x : ℝ) - poly m x z| = abs (16*m^3*t - |poly m x z|) := by
    by_cases q : x < 0
    · rw [sign,if_pos q,abs_of_nonpos (show poly m x z ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg q.le p),Int.cast_neg,Int.cast_one,mul_neg,mul_one]
      rw [← abs_neg (-(16*m^3*t) - poly m x z)]
      congr 1
      ring
    · rw [sign,if_neg q,abs_of_nonneg (show 0 ≤ poly m x z from
        mul_nonneg (le_of_not_gt q) p),Int.cast_one,mul_one]
  rw [a]
  have f : abs (16*m^3*t - |poly m x z|) *(16*m^3*t + |poly m x z|) ≤
      157*m^3*(9*z^2) := by
    rw [← abs_of_nonneg (show 0 ≤ 16*m^3*t + |poly m x z| by positivity),
      ← abs_mul,mul_comm (16*m^3*t - |poly m x z|),← sq_sub_sq,sq_abs]
    exact g
  apply le_of_mul_le_mul_left _ (show 0 < (53/2)*m^3 by positivity)
  linarith only [f,mul_le_mul_of_nonneg_left s (abs_nonneg (16*m^3*t - |poly m x z|)),
    mul_nonneg (pow_nonneg hp.le 3) (sq_nonneg z)]
#print axioms careful
#print axioms fine_sign
end Bounds552.Cubic
