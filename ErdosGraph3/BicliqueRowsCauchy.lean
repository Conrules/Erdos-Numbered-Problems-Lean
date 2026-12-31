import ErdosGraph3.BicliqueRowsBase
import Mathlib.Algebra.Order.Chebyshev

/-!
# Counting shared neighbours

A cap on pairwise common neighbourhoods gives a quadratic
inequality and a linear bound tangent to its leading term.
-/

noncomputable section
namespace Bounds560.Rows
open Finset Real Bounds560.Code
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ} {m n k : ℕ}

lemma restrict (h : cap A X Y z) (l : H ⊆ X) : cap A H Y z :=
  fun x i y j => h x (l i) y (l j)

lemma pairs (h : cap A X Y z) (p : 0 ≤ z) :
    (∑ x ∈ X, ∑ y ∈ X, common A Y x y) ≤ (#X:ℝ) * (#Y + #X*z) := by
  have l (x : V) (i : x ∈ X) :
      (∑ y ∈ X, common A Y x y) ≤ (#Y:ℝ) + #X*z := by
    have j (y : V) (m : y ∈ X) :
        common A Y x y ≤ (if x = y then (#Y:ℝ) else 0) + z := by
      by_cases e : x = y
      · rw [if_pos e,common_eq]
        exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (le_add_of_nonneg_right p)
      rw [if_neg e,zero_add]
      exact h x i y m e
    simpa only [sum_add_distrib,sum_ite_eq,if_pos i,sum_const,nsmul_eq_mul] using sum_le_sum j
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum l

theorem cauchy (h : cap A X Y z) (p : 0 ≤ z) :
    edges A X Y ^ 2 ≤ (#Y:ℝ) * (#X * (#Y + #X*z)) := by
  have g := gram X Y (entry A) (fun _ => 1)
  simp only [one_mul] at g
  have m := pairs h p
  unfold common at m
  rw [g] at m
  unfold edges count
  rw [sum_comm]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _))

lemma surplus (h : cap A X Y z) (p : 0 ≤ z) :
    edges A X Y ≤ (#X:ℝ) * ((#Y:ℝ)/4+z) + #Y := by
  rcases eq_or_ne (#X) 0 with e|e
  · rw [card_eq_zero.mp e]
    simp [edges]
  have b : 0 < (#X:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)
  have g := first X Y (sign A)
  simp only [sign_dot,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at g
  apply le_of_mul_le_mul_left _ b
  unfold edges
  linarith only [pairs h p,g]
#print axioms pairs
#print axioms cauchy
#print axioms surplus
end Bounds560.Rows
