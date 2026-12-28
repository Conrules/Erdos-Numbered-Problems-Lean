import ErdosGraph3.CubeAveraging
import Mathlib.Tactic.FieldSimp

/-!
# Falling factors in the deletion of coordinate sets

A statistic supported on sets of size k+1 survives r−k−1 of the
r deletions. Divide by (r−1)(r−2)…(r−k) so that it behaves under
deletion like a sum of singleton weights. This permits simultaneous
averaging of terms with different support sizes.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

def fall : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, r => fall k r * (r - 1 - k)

theorem fall_slide (k : ℕ) (r : ℝ) :
    fall k (r - 1) * (r - 1) = fall k r * (r - 1 - k) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall,fall,Nat.cast_succ]
    linear_combination (r - 1 - 1 - k) * ih

theorem fall_pos {k : ℕ} {r : ℝ} (h : (k : ℝ) < r) : 0 < fall k r := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [Nat.cast_succ] at h
    rw [fall]
    exact mul_pos (ih (by linarith)) (by linarith)

theorem fall_nat_pos {k r : ℕ} (h : k < r) : 0 < fall k r :=
  fall_pos (by exact_mod_cast h)

theorem fall_lower {k r : ℕ} (h : 2 * k ≤ r) : ((r : ℝ) / 2)^k ≤ fall k r := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    have t : 2 * ((k : ℝ) + 1) ≤ r := by exact_mod_cast h
    rw [pow_succ,fall]
    exact mul_le_mul (ih (by omega)) (by linarith) (by positivity)
      (fall_nat_pos (show k < r by omega)).le

variable {V : Type*}

def Scales (k : ℕ) (w : Finset V → ℝ) :=
  ∀ J : Finset V, (∑ a ∈ J, w (J.erase a)) = ((J.card : ℝ) - 1 - k) * w J

def adjusted (k m : ℕ) (w : Finset V → ℝ) (J : Finset V) :=
  fall k m / fall k J.card * w J

theorem Scales.adjust {k m : ℕ} {w : Finset V → ℝ} (h : Scales k w)
    (J : Finset V) (z : k + 1 < J.card) :
    (∑ a ∈ J, adjusted k m w (J.erase a)) =
      (J.card - (1 : ℝ)) * adjusted k m w J := by
  have b : (k : ℝ) + 1 < J.card := by exact_mod_cast z
  have p := fall_pos (show (k : ℝ) < J.card - 1 by linarith)
  have q := fall_nat_pos (show k < J.card by omega)
  have e (a : V) (ha : a ∈ J) : adjusted k m w (J.erase a) =
      fall k m / fall k (J.card - 1) * w (J.erase a) := by
    rw [adjusted,card_erase_of_mem ha,Nat.cast_sub (by omega : 1 ≤ J.card),Nat.cast_one]
  rw [sum_congr rfl e,← mul_sum,h J,adjusted]
  have i := fall_slide k J.card
  field_simp
  linear_combination -fall k m * w J * i

#print axioms fall_lower
#print axioms Scales.adjust
end Bounds86
