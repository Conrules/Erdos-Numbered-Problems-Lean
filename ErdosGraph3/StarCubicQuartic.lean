import ErdosGraph3.StarCubicPolynomial

/-!
# A quartic error certificate at m=28

The next coefficient is 5/32 at this value of m.
The identity after squaring starts at degree five,
and the small defect radius bounds the absolute
error by the square of the defect eigenvalue.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset Real
open scoped Classical

variable {x z t : ℝ}

def quart (x z : ℝ) := x*(351232+6272*z+168*z^2+5*z^3+(5/32)*z^4)

lemma quart_expand (x z : ℝ) : quart x z = poly 28 x z + (5/32)*x*z^4 := by
  rw [quart,poly]
  ring

lemma quart_identity (tm : t^2 = 28) (e : x^2 = 28-z) :
    (351232*t)^2 - (quart x z)^2 =
      (98784+1470*z+135/4*z^2+225/256*z^3+25/1024*z^4)*z^5 := by
  rw [quart,mul_pow (351232:ℝ) t,mul_pow x,tm,e]
  ring

lemma quart_range (hz : |z| ≤ 3) :
    |98784+1470*z+135/4*z^2+225/256*z^3+25/1024*z^4| ≤ 104000 ∧
    330000 ≤ 351232+6272*z+168*z^2+5*z^3+(5/32)*z^4 := by
  have a := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at a
  have b := pow_le_pow_left₀ (abs_nonneg _) hz 3
  rw [← abs_pow] at b
  have c := pow_le_pow_left₀ (abs_nonneg _) hz 4
  rw [← abs_pow] at c
  rw [abs_le] at hz b c ⊢
  constructor
  · constructor <;> linarith only [hz,a,b,c,sq_nonneg z]
  linarith only [hz,b,c,sq_nonneg z]

theorem quart_sign (ht : 5 ≤ t) (tm : t^2 = 28) (e : x^2 = 28-z)
    (hz : |z| ≤ 3) :
    |351232*t*(sign x : ℝ) - quart x z| ≤ z^2 := by
  have hp : 0 < t := by linarith only [ht]
  obtain ⟨b,c⟩ := quart_range hz
  have p := (show (0:ℝ) ≤ 330000 by norm_num).trans c
  have g : |(351232*t)^2 - (quart x z)^2| ≤ 104000*(27*z^2) := by
    rw [quart_identity tm e,abs_mul,abs_pow,show |z|^5 = |z|^3*|z|^2 by ring,sq_abs]
    have q : |z|^3 ≤ 27 := (pow_le_pow_left₀ (abs_nonneg _) hz 3).trans_eq (by norm_num)
    exact mul_le_mul b (mul_le_mul_of_nonneg_right q (sq_nonneg _))
      (by positivity) (by norm_num)
  have r : 5 ≤ |x| := by
    by_contra! w
    have i := pow_lt_pow_left₀ w (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
    rw [sq_abs,e] at i
    linarith only [i,(abs_le.mp hz).2]
  have s : 1650000 ≤ |quart x z| := by
    rw [quart,abs_mul,abs_of_nonneg p]
    exact le_trans (by norm_num : (1650000:ℝ) ≤ 5*330000)
      (mul_le_mul r c (by norm_num) (abs_nonneg _))
  have a : |351232*t*(sign x : ℝ) - quart x z| = abs (351232*t - |quart x z|) := by
    by_cases q : x < 0
    · rw [sign,if_pos q,abs_of_nonpos (show quart x z ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg q.le p),Int.cast_neg,Int.cast_one,mul_neg,mul_one]
      rw [← abs_neg (-(351232*t) - quart x z)]
      congr 1
      ring
    · rw [sign,if_neg q,abs_of_nonneg (show 0 ≤ quart x z from
        mul_nonneg (le_of_not_gt q) p),Int.cast_one,mul_one]
  rw [a]
  have f : abs (351232*t - |quart x z|) *(351232*t + |quart x z|) ≤
      104000*(27*z^2) := by
    rw [← abs_of_nonneg (show 0 ≤ 351232*t + |quart x z| by positivity),
      ← abs_mul,mul_comm (351232*t - |quart x z|),← sq_sub_sq,sq_abs]
    exact g
  have k : 3000000 ≤ 351232*t + |quart x z| := by linarith only [ht,s]
  linarith only [f,mul_le_mul_of_nonneg_left k (abs_nonneg (351232*t - |quart x z|)),
    sq_nonneg z]
#print axioms quart_expand
#print axioms quart_identity
#print axioms quart_sign
end Bounds552.Cubic
