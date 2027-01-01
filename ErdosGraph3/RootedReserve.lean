import ErdosGraph3.RootedMiss
import ErdosGraph3.GapSpencerCoarse

/-!
# The diagonal order pays for the whole reserve

The polynomial reserve is already covered by 2^(n/2)
at all n at least 128. We use a tangent to the logarithm
at the initial order to make the cutoff explicit.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

open Real

lemma polynomial (l : 4 ≤ n) : reserve n (n+n) ≤ 2*(4*n)^7 := by
  have p : 0 < 4*n := by omega
  have a := Nat.pow_le_pow_left (by omega : 2*n+8 ≤ 4*n) 7
  have b : n+n+(2*n+1)*n + (n+n)*(2*n) ≤ (4*n)^7 := by
    apply le_trans _ (Nat.pow_le_pow_right p (by decide : 2 ≤ 7))
    nlinarith
  unfold reserve
  omega

lemma exponential (l : 128 ≤ n) : 2*(4*(n:ℝ))^7 ≤ 2^((n:ℝ)/2) := by
  have q : (128:ℝ) ≤ n := by exact_mod_cast l
  have p : 0 < (n:ℝ) := by linarith
  have h : log (4*(n:ℝ)) ≤ 9*log 2 + (n:ℝ)/128 - 1 := by
    have a := log_le_sub_one_of_pos (show 0 < (n:ℝ)/128 by positivity)
    rw [show 4*(n:ℝ) = 2^9*((n:ℝ)/128) by ring,
      log_mul (by positivity) (by positivity),log_pow]
    push_cast
    linarith only [a]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_rpow (by norm_num)]
  push_cast
  have a := mul_nonneg (sub_nonneg.mpr q)
    (show (0:ℝ) ≤ log 2 - 7/64 by linarith only [log_two_gt_d9])
  linarith only [a,h]

theorem reserve_le (l : 128 ≤ n) : reserve n (n+n) ≤ RamseyGaps.diag n := by
  apply Nat.cast_le (α := ℝ) |>.mp
  have a := (Nat.cast_le (α := ℝ)).mpr (polynomial (by omega : 4 ≤ n))
  push_cast at a
  exact a.trans ((exponential l).trans (Spencer.over (by omega)).le)

#print axioms polynomial
#print axioms exponential
#print axioms reserve_le
end Bounds545.Forest
