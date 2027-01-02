import ErdosGraph3.LocalFlagScale

/-!
# Control of both ends of a dyadic interval

When the smaller field first fails to supply enough flags,
the next one incurs only a constant-factor increase in the
independence bound.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

lemma within (h : Fits p q d) (l : 1 ≤ d) (e : 1 ≤ a)
    (u : n ≤ capacityN d (a+1)) : H p q n ≤ 131072*2^a*(a*d+1)^4 := by
  have b : (a+1)*d+1 ≤ 2*(a*d+1) := by
    rw [Nat.succ_mul]
    have : d ≤ a*d := Nat.le_mul_of_pos_left d e
    omega
  apply (finite h l (by omega : 2 ≤ a+1) u).le.trans
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 4)).trans_eq ?_
  rw [pow_succ (2:ℕ) a]
  ring

lemma log_H (h : Fits p q d) (l : 1 ≤ d) (e : 1 ≤ a)
    (v : 1 ≤ n) (u : n ≤ capacityN d (a+1)) :
    log (H p q n) ≤ log 131072 + a*log 2 + 4*log (a*(d:ℝ)+1) := by
  have b : (0:ℝ) < H p q n := by exact_mod_cast H_pos v
  have r : (H p q n:ℝ) ≤ 131072*2^a*((a:ℝ)*d+1)^4 := by
    exact_mod_cast within h l e u
  have t := log_le_log b r
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow] at t
  simpa only [Nat.cast_ofNat] using t

lemma log_N (s : capacityN d a < n) :
    (a:ℝ)*d*log 2 + 3*log (a*(d:ℝ)+1) < log n := by
  have b : (2:ℝ)^(a*d)*((a:ℝ)*d+1)^3 < n := by unfold capacityN at s;exact_mod_cast s
  have t := log_lt_log (by positivity) b
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at t
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using t

#print axioms within
#print axioms log_H
#print axioms log_N
end Bounds667.Flags
