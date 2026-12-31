import ErdosGraph3.HyperRamseyAvoid
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Pairing opposite factors in a falling factorial

A shift by half the spread of the factors improves the finite
local-lemma bound, even for small uniformities.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

lemma mid_pos (h : t ≤ n) : 0 < (n:ℝ)-((t:ℝ)-1)/2 := by
  have u : (t:ℝ) ≤ n := by exact_mod_cast h
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem centered (h : t ≤ n) :
    (t.factorial:ℝ)*n.choose t ≤ ((n:ℝ)-((t:ℝ)-1)/2)^t := by
  let f : ℕ → ℝ := fun i => ↑(n-i)
  have e : (t.factorial:ℝ)*n.choose t = ∏ i ∈ range t, f i := by
    rw [←Nat.cast_mul,←Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  let d := (n:ℝ)-((t:ℝ)-1)/2
  have p : 0 < d := mid_pos h
  have q : ∀ i ∈ range t, f i * f (t-1-i) ≤ d^2 := by
    intro i j
    have a := mem_range.mp j
    unfold f d
    rw [Nat.cast_sub (by omega : i ≤ n),Nat.cast_sub (by omega : t-1-i ≤ n),
      Nat.cast_sub (by omega : i ≤ t-1),Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one]
    nlinarith only [sq_nonneg ((t:ℝ)-1-2*i)]
  have w := prod_le_prod (fun i _ => show 0 ≤ f i * f (t-1-i) by unfold f; positivity) q
  rw [prod_mul_distrib,prod_range_reflect,prod_const,card_range,←sq,pow_right_comm] at w
  rw [e]
  exact le_of_sq_le_sq w (pow_nonneg p.le t)

#print axioms centered
end Bounds562
