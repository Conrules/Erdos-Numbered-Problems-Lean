import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity

/-!
# A polynomial approximation to the sign count

Adapt the sign-count method used for Erdős 552 by Kawane
(Zenodo 24952193) and Alcántara (github.com/juanfran/erdos-552-cycle-star).
We use a polynomial identity with an error proportional to the
square of the defect eigenvalue. This permits summation with the
exact second moment, with no infinite series.
-/

noncomputable section
namespace Bounds552
open Finset

def sign (x : ℝ) : ℤ := if x < 0 then -1 else 1

def approx (m x z : ℝ) := x*(8*m^2 + 4*m*z + 3*z^2)

variable {m t r x z : ℝ}

theorem approx_sq (tm : t^2 = m) (e : x^2 = m-z) :
    (8*m^2*t)^2 - (approx m x z)^2 = (40*m^2 + 15*m*z + 9*z^2)*z^3 := by
  rw [approx,mul_pow (8*m^2) t,mul_pow x,tm,e]
  ring

theorem approx_sign (hp : 0 < m) (ht : 0 ≤ t) (tm : t^2 = m) (e : x^2 = m-z)
    (hz : |z| ≤ r) (hr : r ≤ m) :
    |8*m^2*t*(sign x : ℝ) - approx m x z| *t ≤ 8*r*z^2 := by
  have w := hz.trans hr
  have wz : z^2 ≤ m^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) w 2
  have u : |40*m^2 + 15*m*z + 9*z^2| ≤ 64*m^2 := by
    obtain ⟨l,b⟩ := abs_le.mp w
    rw [abs_le]
    constructor <;> nlinarith only [wz,sq_nonneg m,sq_nonneg z,
      mul_le_mul_of_nonneg_left l hp.le,mul_le_mul_of_nonneg_left b hp.le]
  have g : |(8*m^2*t)^2 - (approx m x z)^2| ≤ 64*m^2*(r*z^2) := by
    rw [approx_sq tm e,abs_mul,show z^3 = z*z^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg z)]
    exact mul_le_mul u (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
      (by positivity) (by positivity)
  have p : 0 ≤ 8*m^2+4*m*z+3*z^2 := by
    nlinarith only [sq_nonneg (2*m+z),sq_nonneg m,sq_nonneg z]
  have a : |8*m^2*t*(sign x : ℝ) - approx m x z| = abs (8*m^2*t - |approx m x z|) := by
    by_cases q : x < 0
    · rw [sign,if_pos q,abs_of_nonpos (show approx m x z ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg q.le p),Int.cast_neg,Int.cast_one,mul_neg,mul_one]
      rw [← abs_neg (-(8*m^2*t) - approx m x z)]
      congr 1
      ring
    · rw [sign,if_neg q,abs_of_nonneg (show 0 ≤ approx m x z from
        mul_nonneg (le_of_not_gt q) p),Int.cast_one,mul_one]
  rw [a]
  have f : abs (8*m^2*t - |approx m x z|) *(8*m^2*t + |approx m x z|) ≤ 64*m^2*(r*z^2) := by
    rw [← abs_of_nonneg (show 0 ≤ 8*m^2*t + |approx m x z| by positivity),
      ← abs_mul,mul_comm (8*m^2*t - |approx m x z|),← sq_sub_sq,sq_abs]
    exact g
  apply le_of_mul_le_mul_left _ (show 0 < 8*m^2 by positivity)
  linarith only [f,mul_nonneg (abs_nonneg (8*m^2*t - |approx m x z|))
    (abs_nonneg (approx m x z))]

theorem even_signs {V : Type} [Fintype V] (a : V → ℝ) (ev : Even (Fintype.card V)) :
    Even (∑ x, sign (a x)) := by
  have e : (∑ x, sign (a x)) = (Fintype.card V : ℤ) -
      2*(∑ x, if a x < 0 then (1 : ℤ) else 0) := by
    rw [← card_univ,mul_sum]
    calc
      _ = ∑ x, ((1 : ℤ) - 2*(if a x < 0 then (1 : ℤ) else 0)) := by
        refine sum_congr rfl fun i _ => ?_
        unfold sign
        split <;> norm_num
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [e]
  exact (show Even (Fintype.card V : ℤ) by exact_mod_cast ev).sub (even_two_mul _)

#print axioms approx_sign
end Bounds552
