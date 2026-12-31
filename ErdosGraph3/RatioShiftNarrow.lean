import ErdosGraph3.RatioShiftBase

/-!
# Comparisons after shifting both factors by one

Away from a bounded set of radii, any violation at the original
radius has comparable factors. Increasing the radius by 21 then
absorbs the shift in the two target sizes.
-/

noncomputable section
namespace Bounds627.Shift
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal Bounds627.Area
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ}

lemma exclude (p : 0 < k) (h : s*t ≤ k^2) (v : 21*k < s) :
    log (R (s+1) (t+1)) ≤ diagonal k + 19 := by
  have q : 41*t ≤ 2*(k+1) := by
    apply Nat.le_of_mul_le_mul_right _ p
    nlinarith only [Nat.mul_le_mul_right t v.le,h,Nat.zero_le k,Nat.zero_le (k*t)]
  have c := skew_diag (h.trans (Nat.pow_le_pow_left (Nat.le_succ k) 2)) q
  have a := log_le_log (Nat.cast_pos.mpr (positive s t) : (0:ℝ) < R (s+1) (t+1))
    (Nat.cast_le.mpr c)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (Drops.pos (Nat.succ_pos _)).ne'] at a
  have w := Drops.step p
  unfold Drops.L at w
  unfold diagonal
  linarith only [w,a,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

lemma shifted (p : 0 < k) (b : ε ≤ 1) (q : 200 ≤ ε*k)
    (h : s*t ≤ k^2) (g : diagonal k + ε*k < log (R (s+1) (t+1))) :
    fails (ε/2) s t := by
  have u : s ≤ 21*k := le_of_not_gt fun w => by linarith only [q,g,exclude p h w]
  have v : t ≤ 21*k := by
    by_contra! w
    have r := exclude p (by rw [mul_comm];exact h : t*s ≤ k^2) w
    rw [Blocks.swap] at r
    linarith only [q,g,r]
  refine ⟨k+21,radius h u v,?_⟩
  have j := regular_diagonal k (k+21) p (by omega)
  push_cast at j ⊢
  linarith only [g,q,b,j]
#print axioms exclude
#print axioms shifted
end Bounds627.Shift
