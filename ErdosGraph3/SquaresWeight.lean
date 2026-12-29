import ErdosGraph3.SquaresTotal
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-!
# The coefficient 2−√2 and a remainder term

Each edge receives weight at least 1+1/√2 over its endpoints.
A single mark reduces the charge at its own endpoint only.
Writing c=1−1/√2, the identity
(d−cm)²+2cm(d−m)=d²−m²/2
allows the quadratic budget to control the weighted degrees.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b d : V}

variable [Fintype V]

variable {S T U : Finset V}

def c : ℝ := 1 - Real.sqrt 2 / 2

def factor : ℝ := 2 - c

lemma c_small : 0 < c ∧ c < 1 := by
  have u := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have v := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  unfold c
  constructor <;> nlinarith

lemma factor_gt : 1 < factor := by unfold factor; linarith [c_small.2]

lemma identity (d m : ℝ) :
    2*((d-c*m)^2 + 2*c*m*(d-m)) = 2*d^2 - m^2 := by
  have h : 2*c^2-4*c = -1 := by
    unfold c
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linear_combination m^2 * h

def W (G : SimpleGraph V) (x : V) : ℝ := D G x - c * M G x

def mix (G : SimpleGraph V) (x : V) : ℝ := 2*c*M G x*((D G x:ℝ)-M G x)

lemma mix_nonneg (G : SimpleGraph V) (x : V) : 0 ≤ mix G x := by
  have := c_small.1
  have h : (M G x:ℝ) ≤ D G x := by exact_mod_cast mark_le G x
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h)

lemma local_weight (h : Intersects G) (x : V) :
    (W G x)^2 + mix G x ≤ (charge G x:ℝ)/2 + 19*D G x := by
  have t : 2*(D G x:ℝ)^2 ≤ (M G x:ℝ)^2 + charge G x + 38*D G x := by
    exact_mod_cast centre h x
  unfold W mix
  linarith only [identity (D G x) (M G x), t]

theorem energy_weight (h : Intersects G) (t : ∀ x ∈ U, ns G x ⊆ T) :
    (∑ x ∈ U, (W G x)^2) + (∑ x ∈ U, mix G x) ≤
      (#T:ℝ)^2 + 19*(∑ x ∈ U, (D G x:ℝ)) := by
  have b := sum_le_sum (s := U) fun x _ => local_weight h x
  simp only [div_eq_mul_inv] at b
  rw [sum_add_distrib, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at b
  have v : ∑ x ∈ U, (charge G x:ℝ) ≤ 2*(#T:ℝ)^2 := by exact_mod_cast paid_bound t
  linarith only [v,b]

theorem total_sq (h : Intersects G) (t : ∀ x ∈ U, ns G x ⊆ T) :
    (∑ x ∈ U, W G x)^2 ≤ (#U:ℝ) * ((#T:ℝ)^2 + 19*(∑ x ∈ U, (D G x:ℝ))) := by
  have b := energy_weight h t
  exact (sq_sum_le_card_mul_sum_sq (s := U) (f := W G)).trans
    (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right
      (sum_nonneg (fun x _ => mix_nonneg G x))) b) (by positivity))

#print axioms identity
#print axioms energy_weight
#print axioms total_sq
end Bounds766.Squares
