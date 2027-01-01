import ErdosGraph3.GapTraceNear
import Mathlib.Tactic.LinearCombination

/-!
# Shearer's discrete degree weights

We use the recurrence from J. B. Shearer, A note on the
independence number of triangle-free graphs, II (1991).
The lower bound 2/(d+3) will control second differences.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

def f : ℕ → ℝ
  | 0 => 1
  | n+1 => (1 + (n+1:ℝ)*n*f n) / ((n+1:ℝ)^2 + 1)

def slope (d : ℕ) := f (d-1) - f d

lemma step (n : ℕ) :
    ((n:ℝ)^2 + 1) * f n = 1 + n*(n-1:ℝ)*f (n-1) := by
  cases n with
  | zero => norm_num [f]
  | succ n =>
    rw [f,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
      mul_div_cancel₀ _ (by positivity)]

lemma balance (n : ℕ) :
    (n+1:ℝ) * f n - n*(n-1:ℝ)*slope n = 1 := by
  unfold slope
  linarith only [step n]

lemma floor (n : ℕ) : 2 ≤ (n+3:ℝ) * f n := by
  induction n with
  | zero => norm_num [f]
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one]
    have a := step (n+1)
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Nat.add_sub_cancel] at a
    apply le_of_mul_le_mul_left _ (show 0 < (n+3:ℝ)*((n+1:ℝ)^2+1) by positivity)
    have b : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
      rcases Nat.eq_zero_or_pos n with e|e
      · rw [e];norm_num
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast e))
    linear_combination -(n+4:ℝ)*(n+3)*a + (n+4)*(n+1)*n*ih + b

lemma positive (n : ℕ) : 0 < f n := by
  by_contra! h
  linarith only [floor n,mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (n+3:ℝ) by positivity) h]

#print axioms step
#print axioms balance
#print axioms floor
#print axioms positive
end Bounds544.Shearer
