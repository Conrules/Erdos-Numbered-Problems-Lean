import ErdosGraph3.RatioColorUpper

/-!
# A telescoping bound for the excess over n/p(n)

The drop of the running average bounds the normalized excess.
This controls the sum over every interval of consecutive orders.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

def average (n : ℕ) := budget n / n

def gap (n : ℕ) := (maxChromaticCliqueRatio n - (n:ℝ) / p n) / (n * ((n:ℝ)-1))

lemma gap_nn (h : 0 < n) : 0 ≤ gap n := by
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast h
  exact div_nonneg (sub_nonneg.mpr (lower h))
    (mul_nonneg (by positivity) (sub_nonneg.mpr l))

lemma telescoping (h : 0 < n) : gap (n+1) ≤ average n - average (n+1) := by
  have j : (0:ℝ) < n := by exact_mod_cast h
  have u := p_pos (Nat.succ_pos n)
  have v : budget (n+1) = budget n + 1/(p (n+1):ℝ) := sum_range_succ _ _
  unfold gap average
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  refine (div_le_div_of_nonneg_right
    (sub_le_sub (upper (Nat.succ_pos n)) le_rfl) (by positivity)).trans_eq ?_
  rw [v]
  field_simp
  ring

theorem gap_sum (h : 0 < m) (t : ℕ) :
    (∑ i ∈ range t, gap (m+i+1)) + average (m+t) ≤ average m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,←Nat.add_assoc]
    linarith only [ih,telescoping (show 0 < m+t by omega)]
#print axioms gap_nn
#print axioms telescoping
#print axioms gap_sum
end Bounds627
