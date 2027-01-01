import ErdosGraph3.TriangleGapsRate
import ErdosGraph3.GapBlockPowers

/-!
# A lower benchmark for every interval of gaps

For every length d and starting index at least one,
the disjoint union construction forces a gap at least
(R(3,d+1)−1)/d.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

def benchmark (d : ℕ) : ℝ := ((R 3 (d+1):ℝ)-1) / d

lemma telescope (k d : ℕ) :
    ∑ i ∈ range d, gap (k+i) = (R 3 (k+d):ℝ) - R 3 k := by
  unfold gap
  simpa only [Nat.add_zero,Nat.add_assoc] using
    sum_range_sub (fun i => (R 3 (k+i):ℝ)) d

theorem lower_sum (q : 1 ≤ k) (d : ℕ) :
    (R 3 (d+1):ℝ) - 1 ≤ ∑ i ∈ range d, gap (k+i) := by
  rw [telescope]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have e := Blocks.join 2 m d
  rw [show m+d+1=m+1+d by omega] at e
  have t : (R 3 (m+1):ℝ) + R 3 (d+1) ≤ R 3 (m+1+d) + (1:ℝ) := by exact_mod_cast e
  linarith only [t]

theorem window (q : 1 ≤ k) (p : 1 ≤ d) :
    ∃ j, k ≤ j ∧ j < k+d ∧ benchmark d ≤ gap j := by
  obtain ⟨i,w,h⟩ := exists_max_image (range d) (fun i => gap (k+i))
    (nonempty_range_iff.mpr (by omega))
  have t := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at t
  exact ⟨k+i,Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp w) _,
    (div_le_iff₀ (by positivity)).mpr ((lower_sum q d).trans t)⟩

#print axioms telescope
#print axioms lower_sum
#print axioms window
end Bounds544
