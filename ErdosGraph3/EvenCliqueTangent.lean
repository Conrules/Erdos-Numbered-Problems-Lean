import ErdosGraph3.EvenCliqueIntervals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The ten-cycle count and its comparison function

For the full set of directions the order is 5q^5+q^4.
A tangent bound for the fifth root compares the edge count
with the classical 4(n/5)^(6/5) lower term at the same order.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

open Real

def size (q : ℕ) := 5*q^5+q^4

lemma formula (h : IsPrimePow q) : 4*q^6+10*q^5 ≤ ex (size q) 5 := by
  have w := ten (n := size q) h (m := (q+1)*q^4) le_rfl (by unfold size;exact le_of_eq (by ring))
  convert w using 1
  ring

def main (n : ℕ) := 4*((n:ℝ)/5)^((6:ℝ)/5)

lemma root_bound {x : ℝ} (h : 0 < x) :
    (x^5+x^4/5)^((1:ℝ)/5) ≤ x+1/25 := by
  have f := rpow_one_add_le_one_add_mul_self
    (show (-1:ℝ) ≤ 1/(5*x) from le_trans (show (-1:ℝ) ≤ 0 by norm_num) (by positivity))
    (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)
  have b : (x^5)^((1:ℝ)/5) = x := by
    rw [one_div]
    simpa using Real.pow_rpow_inv_natCast h.le (by decide : (5:ℕ) ≠ 0)
  rw [show x^5+x^4/5 = x^5*(1+1/(5*x)) by field_simp,
    Real.mul_rpow (by positivity) (by positivity),b]
  refine (mul_le_mul_of_nonneg_left f h.le).trans (le_of_eq ?_)
  field_simp
  ring

lemma approximate (h : 0 < q) :
    main (size q) ≤ 4*(q:ℝ)^6 + 24/25*(q:ℝ)^5 + 4/125*(q:ℝ)^4 := by
  have a : (size q : ℝ)/5 = (q:ℝ)^5 + (q:ℝ)^4/5 := by unfold size;push_cast;ring
  rw [main,a,show (6:ℝ)/5 = 1+1/5 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  have y := root_bound (show (0:ℝ) < q by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y
    (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

#print axioms formula
#print axioms root_bound
#print axioms approximate
end Bounds572.Clique
