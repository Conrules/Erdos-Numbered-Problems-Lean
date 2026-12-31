import ErdosGraph3.PlaneTrimAlter

/-!
# Four scalar estimates suffice

Write np = log n + v. Bound each of the three terms
of the miss probability by 1/(3n). The last term uses
separate estimates for the number of certificates and the
probability that a given one occurs.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {n d q : ℕ} {a b c p t u v r x y z : ℝ}

structure Conditions (n d : ℕ) (p t v : ℝ) : Prop where
  pos : 0 < n
  sample : 0 ≤ p
  mean : (n:ℝ)*p = log n + v
  high : log 3 ≤ v
  low : (log n+v)*exp (-t) + t*d + log 3 ≤ v
  prefactor : log n+v ≤ exp (v/2)
  groups : log n + log 3 + d + (d:ℝ)^2 ≤ d*v/2

lemma Conditions.counting (w : Conditions n d p t v) :
    ((n:ℝ)^2)^d*p^d ≤ exp (d*(log n+v/2)) := by
  rw [← mul_pow,exp_nat_mul]
  have a := w.sample
  apply pow_le_pow_left₀ (by positivity)
  have g : 0 < (n:ℝ) := by exact_mod_cast w.pos
  rw [exp_add,exp_log g,sq,mul_assoc,w.mean]
  exact mul_le_mul_of_nonneg_left w.prefactor g.le

lemma Conditions.last (w : Conditions n d p t v) :
    ((n:ℝ)^2)^d*(p^d*exp (d+(d:ℝ)^2-d*(n*p))) ≤ exp (-(log 3+log n)) := by
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right w.counting (exp_pos _).le).trans ?_
  rw [← exp_add,w.mean]
  exact exp_le_exp.mpr (by linarith only [w.groups])

theorem Conditions.rate_le (w : Conditions n d p t v) :
    rate n d p t ≤ 1/(n:ℝ) := by
  have a : exp (-(n*p)) ≤ exp (-(log 3+log n)) :=
    exp_le_exp.mpr (by linarith only [w.mean,w.high])
  have b : exp (n*p*(exp (-t)-1)+t*d) ≤ exp (-(log 3+log n)) := by
    rw [w.mean]
    exact exp_le_exp.mpr (by linarith only [w.low])
  have g : 0 < (n:ℝ) := by exact_mod_cast w.pos
  refine (add_le_add a (add_le_add b w.last)).trans_eq ?_
  rw [exp_neg,exp_add,exp_log g,exp_log (by norm_num)]
  field_simp
  ring
#print axioms Conditions.counting
#print axioms Conditions.last
#print axioms Conditions.rate_le
end Bounds1159
