import ErdosGraph3.GapBlockEstimate
import ErdosGraph3.GapBlockAlong

/-!
# A large increment in every window of d steps

Telescoping and the two off-diagonal contributions give
a large individual jump somewhere in each eligible window.
This controls the spacing between such jumps, without
prescribing which of the d indices must work.
-/

noncomputable section
namespace RamseyGaps.Blocks
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {k l m n s t d : ℕ} {x y : ℝ}

def jump (k : ℕ) := (diag (k+1):ℝ) - diag k

def power (d : ℕ) := ((d:ℝ)+2)/2

lemma telescope (k d : ℕ) : ∑ i ∈ range d, jump (k+i) = (diag (k+d):ℝ) - diag k := by
  unfold jump
  simpa only [Nat.add_zero,Nat.add_assoc] using
    sum_range_sub (fun i => (diag (k+i):ℝ)) d

lemma sum_bound (q : 2 ≤ k) (p : 2 ≤ d) (a : 2 ≤ base d k) :
    2 * base d k ^ power d < (∑ i ∈ range d, jump (k+i)) + 2 := by
  have b : (diag k:ℝ) + 2 * R (d+1) k ≤ diag (k+d) + (2:ℝ) := by
    have h : diag k + 2*R (d+1) k ≤ diag (k+d) + 2 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact along m d
    exact_mod_cast h
  rw [telescope,power]
  linarith only [b,estimate q p a]

theorem block (q : 2 ≤ k) (p : 2 ≤ d) (a : 2 ≤ base d k) :
    ∃ j, k ≤ j ∧ j < k+d ∧ 2 * base d k ^ power d < d * jump j + 2 := by
  obtain ⟨i,w,h⟩ := exists_max_image (range d) (fun i => jump (k+i))
    (nonempty_range_iff.mpr (by omega))
  have t := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul] at t
  exact ⟨k+i,Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp w) _,
    (sum_bound q p a).trans_le (add_le_add t le_rfl)⟩
#print axioms sum_bound
#print axioms block
end RamseyGaps.Blocks
