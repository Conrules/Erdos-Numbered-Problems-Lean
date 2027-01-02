import ErdosGraph3.StarSign

/-!
# A third-order polynomial for the sign count

Keep the cubic term, then bound the error by multiplying
by the sum of absolute values and using a polynomial identity.
Only a bound for the defect eigenvalue is needed.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset Real
open scoped Classical

variable {m x z t : ℝ}

def poly (m x z : ℝ) := x*(16*m^3+8*m^2*z+6*m*z^2+5*z^3)

lemma identity (tm : t^2 = m) (e : x^2 = m-z) :
    (16*m^3*t)^2 - (poly m x z)^2 = (140*m^3+56*m^2*z+35*m*z^2+25*z^3)*z^4 := by
  rw [poly,mul_pow (16*m^3) t,mul_pow x,tm,e]
  ring

lemma control (w : |z| ≤ m) :
    |140*m^3+56*m^2*z+35*m*z^2+25*z^3| ≤ 256*m^3 := by
  have u := (abs_nonneg z).trans w
  calc
    _ ≤ |140*m^3|+|56*m^2*z|+|35*m*z^2|+|25*z^3| :=
      (abs_add_le ..).trans (add_le_add_left
        ((abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)) _)
    _ ≤ 140*m^3+56*m^2*m+35*m*m^2+25*m^3 := by
      simp only [abs_mul,abs_pow,abs_of_nonneg u,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 140),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 56),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 35),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 25)]
      gcongr
    _ = _ := by ring

theorem sign_bound (hm : 3 ≤ m) (ht : 0 ≤ t) (tm : t^2 = m) (e : x^2 = m-z)
    (hz : |z| ≤ 3) :
    |16*m^3*t*(sign x : ℝ) - poly m x z| *t ≤ 1296 := by
  have hp : 0 < m := by linarith
  have w := hz.trans hm
  have g : |(16*m^3*t)^2 - (poly m x z)^2| ≤ 256*m^3*3^4 := by
    rw [identity tm e,abs_mul,abs_pow]
    exact mul_le_mul (control w) (pow_le_pow_left₀ (abs_nonneg _) hz _)
      (by positivity) (by positivity)
  have f : |z|^3 ≤ m^3 := pow_le_pow_left₀ (abs_nonneg _) w _
  rw [← abs_pow] at f
  have p : 0 ≤ 16*m^3+8*m^2*z+6*m*z^2+5*z^3 := by
    linarith only [(abs_le.mp f).1,mul_nonneg hp.le (sq_nonneg z),
      mul_le_mul_of_nonneg_left (abs_le.mp w).1 (sq_nonneg m),pow_nonneg hp.le 3]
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
  have b : abs (16*m^3*t - |poly m x z|) *(16*m^3*t + |poly m x z|) ≤ 256*m^3*3^4 := by
    rw [← abs_of_nonneg (show 0 ≤ 16*m^3*t + |poly m x z| by positivity),
      ← abs_mul,mul_comm (16*m^3*t - |poly m x z|),← sq_sub_sq,sq_abs]
    exact g
  apply le_of_mul_le_mul_left _ (show 0 < 16*m^3 by positivity)
  linarith only [b,mul_nonneg (abs_nonneg (16*m^3*t - |poly m x z|))
    (abs_nonneg (poly m x z))]
#print axioms identity
#print axioms control
#print axioms sign_bound
end Bounds552.Cubic
