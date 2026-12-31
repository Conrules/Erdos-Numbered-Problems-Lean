import ErdosGraph3.PlaneWeightsProfile
import Mathlib.Algebra.BigOperators.Intervals

/-!
# A summable profile independent of the cap

Reverse the portion to the left of the cap so the two
sides have the same geometric majorant.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

lemma profile_sum (H k : ℕ) : ∑ i ∈ range (k+1), profile H i ≤ 8 := by
  have mono {i j : ℕ} (h : i ≤ j) :
      ∑ x ∈ range i, profile H x ≤ ∑ x ∈ range j, profile H x := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => profile_nn _ i
  refine (mono (show k+1 ≤ H+(k+1) by omega)).trans ?_
  rw [sum_range_add]
  have r : ∑ i ∈ range (k+1), profile H (H+i) ≤ 4 :=
    (sum_le_sum fun i _ => right_profile H i).trans (geometric _)
  have l : ∑ i ∈ range H, profile H i ≤ 4 := by
    refine (mono (Nat.le_succ H)).trans ?_
    rw [← sum_range_reflect]
    refine le_trans (sum_le_sum ?_) (geometric _)
    intro i hi
    have h := mem_range.mp hi
    have e := left_profile (H+1-1-i) i
    rw [show H+1-1-i+i = H by omega] at e
    exact e
  exact (add_le_add l r).trans (by norm_num)
#print axioms profile_sum
end Bounds1159.Greedy
