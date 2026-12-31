import ErdosGraph3.RamseyMeshRamsey
import ErdosGraph3.GapTraceRatio
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Controlling successive logarithmic increments

The previously proved trace bound gives a uniform step bound of four
in natural logarithms.
-/

noncomputable section
namespace RamseyGaps.Drops
open Finset Real Filter RamseyGaps.Inverse RamseyGaps.Mesh
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

def L (k : ℕ) := log (diag k)

lemma pos (i : 0 < n) : 0 < (diag n:ℝ) :=
  Nat.cast_pos.mpr (i.trans_le (Spencer.trivial_size i))

lemma monotone (i : 0 < n) (h : n ≤ m) : L n ≤ L m :=
  log_le_log (pos i) (Nat.cast_le.mpr (ordered diagonal i h))

lemma step (i : 0 < n) : L (n+1) ≤ L n + 4 := by
  have h : (diag (n+1):ℝ) ≤ (diag n:ℝ)*26 := by
    exact_mod_cast (show diag (n+1) ≤ diag n * 26 by
      have := Trace.diagonal_ratio i
      omega)
  have b : log 26 < 4 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
      (by linarith only [exp_one_gt_d9] : (5:ℝ)/2 ≤ exp 1) 4
    rw [←exp_nat_mul] at t
    norm_num at t
    linarith
  have g := log_le_log (pos (Nat.succ_pos n)) h
  rw [log_mul (pos i).ne' (by norm_num)] at g
  unfold L
  linarith only [b,g]

theorem increment (i : 0 < n) (h : n ≤ m) :
    L m ≤ L n + 4*((m:ℝ)-n) := by
  induction m,h using Nat.le_induction with
  | base => simp
  | succ m l ih =>
    rw [Nat.cast_succ]
    linarith only [ih,step (i.trans_le l)]
#print axioms monotone
#print axioms step
#print axioms increment
end RamseyGaps.Drops
