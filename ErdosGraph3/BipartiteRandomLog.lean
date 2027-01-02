import ErdosGraph3.BipartiteRandomTest
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quadratic concentration for the forcing order

Apply the logarithm to the generating function. Setting the
weight equal to the relative shortfall gives a quadratic bound.
-/

noncomputable section
namespace Bounds558.Sample
open Finset SimpleGraph Real
open scoped Classical

variable {V I E : Type} {A B : Finset V} {n m k s t j : ℕ} {z x y a b c : ℝ}

open Moment (R forced)

lemma quadratic (p : 0 ≤ z) : z-z^2/2 ≤ log (1+z) := by
  refine le_trans ?_ (le_log_one_add_of_nonneg p)
  rw [le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ z^3 by positivity]

lemma log_test (h : Forces k s t n) (a : 1 ≤ k) (u : 1 ≤ n) (p : 0 ≤ z) :
    (t:ℝ)*(z-z^2/2) ≤ log k + s*log n + n*(z/(k:ℝ)^s) := by
  have e := Real.log_le_log (by positivity) (simple h a p)
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity)
    (by positivity),log_pow,log_pow] at e
  have f := Real.log_le_sub_one_of_pos (show 0 < 1+z/(k:ℝ)^s by positivity)
  rw [add_sub_cancel_left] at f
  exact (mul_le_mul_of_nonneg_left (quadratic p) (Nat.cast_nonneg t)).trans
    (e.trans (add_le_add_right (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg n)) _))

def cost (k s t : ℕ) : ℝ := log k + s*log ((t:ℝ)*k^s)

theorem deficit (h : Forces k s t n) (a : 1 ≤ k) (u : 1 ≤ n)
    (p : 0 ≤ z) (w : (n:ℝ) ≤ (1-z)*((t:ℝ)*k^s)) :
    (t:ℝ)*z^2 ≤ 2*cost k s t := by
  have v : (n:ℝ) ≤ (t:ℝ)*k^s :=
    w.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  have d := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) v)
    (Nat.cast_nonneg s)
  have l : (n:ℝ)*(z/(k:ℝ)^s) ≤ (1-z)*t*z := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right w p]
  unfold cost
  linarith only [d,l,log_test h a u p]

#print axioms quadratic
#print axioms log_test
#print axioms deficit
end Bounds558.Sample
