import ErdosGraph3.RatioColorGap
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A convergent series measuring the chromatic excess

The sum starting at order two is at most one. The tail after m
has an upper bound for each choice of a positive cutoff k.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma average_nn (n : ℕ) : 0 ≤ average n := by
  unfold average budget
  positivity

lemma gap_bounded (h : 0 < m) (t : ℕ) :
    (∑ i ∈ range t, gap (m+i+1)) ≤ average m := by
  linarith only [gap_sum h t,average_nn (m+t)]

theorem gap_summable (h : 0 < m) : Summable (fun i => gap (m+i+1)) :=
  summable_of_sum_range_le (fun _ => gap_nn (by omega)) (gap_bounded h)

theorem gap_tail (h : 0 < m) :
    (∑' i : ℕ, gap (m+i+1)) ≤ average m :=
  (gap_summable h).tsum_le_of_sum_range_le (gap_bounded h)

theorem gap_total : (∑' i : ℕ, gap (1+i+1)) ≤ 1 := by
  refine (gap_tail (by decide : 0 < 1)).trans ?_
  simpa only [average,Nat.cast_one,div_one] using budget_small 1

theorem gap_cutoff (h : 0 < m) (a : 0 < k) :
    (∑' i : ℕ, gap (m+i+1)) ≤ (k:ℝ) / m + 1 / (p k:ℝ) := by
  apply (gap_tail h).trans
  unfold average
  refine (div_le_div_of_nonneg_right (split m a) (by positivity)).trans_eq ?_
  rw [add_div,div_right_comm (m:ℝ) (p k:ℝ) m,div_self (by positivity)]
#print axioms gap_summable
#print axioms gap_tail
#print axioms gap_total
#print axioms gap_cutoff
end Bounds627
