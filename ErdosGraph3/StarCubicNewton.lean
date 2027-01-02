import ErdosGraph3.StarCubicTwenty

/-!
# A positive inverse-square-root iteration at degree twenty

The relative residual squares at every step, up to a
factor bounded by one. Both recurrence relations have
nonnegative coefficients in the defect eigenvalue.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {U D B : Matrix V V ℝ}
  {g f : V → ℝ}

def err (z : ℝ) : ℕ → ℝ
  | 0 => (6+z)/25
  | n+1 => err z n * err z n * (3+err z n)/4

def step (z : ℝ) : ℕ → ℝ
  | 0 => 1/5
  | n+1 => step z n * (1+err z n/2)

lemma bounds {z : ℝ} (b : |z| ≤ 3) (n : ℕ) :
    0 ≤ err z n ∧ err z n ≤ (1/2:ℝ)^(2^n) ∧ 0 ≤ step z n := by
  induction n with
  | zero =>
    rw [abs_le] at b
    rw [err,step,pow_zero,pow_one]
    constructor
    · linarith
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨l,u,p⟩ := ih
    have r : err z n ≤ 1 :=
      u.trans (pow_le_one₀ (by norm_num) (by norm_num))
    rw [err,step,pow_succ 2, pow_mul]
    refine ⟨by positivity,?_,by positivity⟩
    linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg (err z n)),
      pow_le_pow_left₀ l u 2]

lemma identity {z : ℝ} (n : ℕ) : 1-(19-z)*(step z n)^2 = err z n := by
  induction n with
  | zero => rw [err,step]; ring
  | succ n ih =>
    rw [step,err,mul_pow,← mul_assoc,show (19-z)*step z n^2 = 1-err z n by linarith only [ih]]
    ring

lemma uniform {x z : ℝ} (b : |z| ≤ 3) (e : x^2 = 19-z) (n : ℕ) :
    |(sign x : ℝ) - x*step z n| ≤ (1/2:ℝ)^(2^n) := by
  obtain ⟨l,u,p⟩ := bounds b n
  have w : (x*step z n)^2 = 1-err z n := by
    rw [mul_pow,e]
    linarith only [identity (z := z) n]
  apply le_trans _ u
  by_cases q : x < 0
  · have t := mul_nonpos_of_nonpos_of_nonneg q.le p
    rw [sign,if_pos q,Int.cast_neg,Int.cast_one,abs_le]
    constructor <;> nlinarith only [w,t,l,sq_nonneg (x*step z n+1)]
  have t := mul_nonneg (not_lt.mp q) p
  rw [sign,if_neg q,Int.cast_one,abs_le]
  constructor <;> nlinarith only [w,t,l,sq_nonneg (x*step z n-1)]
end Lift
#print axioms Lift.bounds
#print axioms Lift.identity
#print axioms Lift.uniform
end Bounds552.Cubic
