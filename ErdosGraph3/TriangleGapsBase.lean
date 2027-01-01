import ErdosGraph3.TrianglePotentialLog
import ErdosGraph3.GapBlockAlong

/-!
# Weighted gaps for Erdős 544(ii)

Write the gap with a real subtraction, as in the statement
in Formal Conjectures. The normalization will be used to
count the exceptional indices for sublinearity.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

def gap (k : ℕ) : ℝ := (R 3 (k+1):ℝ) - R 3 k

def L (k : ℕ) : ℝ := log (k+2:ℝ) - 1

def cost (k : ℕ) : ℝ := gap k * L k / k

def level (k : ℕ) : ℝ := R 3 (k+1) * L k / k

lemma L_mono : Monotone L := by
  intro a b t
  unfold L
  gcongr

lemma L_pos (p : 2 ≤ k) : 0 < L k := by
  apply lt_of_lt_of_le _ (L_mono p)
  rw [L,Nat.cast_ofNat,show (2+2:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_gt_d9]

lemma gap_nonneg (p : 1 ≤ k) : 0 ≤ gap k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply sub_nonneg.mpr
  have t : R 3 (j+1) ≤ R 3 (j+1+1) := by
    rw [Blocks.swap 2 j,Blocks.swap 2 (j+1)]
    exact Blocks.enlarge (Nat.le_succ _)
  exact_mod_cast t

lemma cost_nonneg (p : 2 ≤ k) : 0 ≤ cost k := by
  exact div_nonneg (mul_nonneg (gap_nonneg (by omega)) (L_pos p).le) (Nat.cast_nonneg _)

lemma level_le (p : 2 ≤ k) : level k ≤ k := by
  have q : 0 < k := by omega
  rw [level,div_le_iff₀ (by positivity),← sq]
  exact Shearer.upper p

#print axioms L_mono
#print axioms L_pos
#print axioms gap_nonneg
#print axioms cost_nonneg
#print axioms level_le
end Bounds544
