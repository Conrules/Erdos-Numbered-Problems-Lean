import ErdosGraph3.PlaneWeightsSeed

/-!
# Comparing neighbours in the exponential series

In a window of length y with y² ≤ x around the mode,
the ratio of two adjacent terms costs at most exp(1/y)
in the direction used for the estimate.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

def term (x : ℝ) (s : ℕ) := x^s/(s.factorial:ℝ)

lemma term_nn (u : 0 ≤ x) (s : ℕ) : 0 ≤ term x s := by unfold term; positivity

lemma term_link (x : ℝ) (s : ℕ) :
    term x (s+1)*((s:ℝ)+1) = term x s*x := by
  have c : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [term,term,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

lemma decrease (p : 0 ≤ x) (h : x ≤ (s:ℝ)+1) :
    term x (s+1) ≤ term x s := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (s:ℝ)+1)
  rw [term_link]
  exact mul_le_mul_of_nonneg_left h (term_nn p s)

lemma neighbour (p : 0 < x) (v : 0 < y) (a : y^2 ≤ x) (w : (s:ℝ)+1 ≤ x+y) :
    term x s ≤ exp (1/y)*term x (s+1) := by
  have c : y ≤ x*(1/y) := by
    rw [← mul_div_assoc,mul_one]
    apply (le_div_iff₀ v).mpr
    rwa [←sq]
  have g := mul_le_mul_of_nonneg_left (add_one_le_exp (1/y)) p.le
  have t : (s:ℝ)+1 ≤ exp (1/y)*x := by linarith
  apply le_of_mul_le_mul_right _ p
  rw [← term_link]
  exact (mul_le_mul_of_nonneg_left t (term_nn p.le _)).trans_eq (by ring)
#print axioms term_link
#print axioms decrease
#print axioms neighbour
end Bounds1159.Greedy
