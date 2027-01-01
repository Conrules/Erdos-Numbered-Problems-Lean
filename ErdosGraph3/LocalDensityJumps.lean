import ErdosGraph3.LocalDensityPower

/-!
# Two strict increases for every p ≥ 4

Write the number of vertices in the local test as p+2.
At q = choose(p,2) + 1 the exponent is exactly one half.
Both this value and the final value are approached by a
strict increase from the preceding integer in the live range.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

open Bounds627.Scale (logs loglog)
open scoped Topology
variable {n p q r m k : ℕ} {u v A₀ ε : ℝ} {f : ℕ → ℝ}

lemma pair_count (p : ℕ) :
    (p+2).choose 2 = p.choose 2 + 2*p + 1 := by
  rw [Nat.choose_succ_succ (p+1) 1,Nat.choose_succ_succ p 1]
  simp only [Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
  omega

lemma last_count (p : ℕ) :
    (p+2).choose 2 = (p+1).choose 2 + (p+1) := by
  rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]

theorem exact_mid (h : 1 ≤ p) : c (p+2) (p.choose 2 + 1) = 1/2 := by
  have w : 2*p + (p.choose 2+1) = (p+2).choose 2 := by rw [pair_count];omega
  refine le_antisymm ((upper (by omega) (by omega) w).trans ?_) (square_root le_rfl w)
  have a : 0 < (p:ℝ) := by exact_mod_cast h
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem jump_mid (h : 2 ≤ p) :
    c (p+2) (p.choose 2) < c (p+2) (p.choose 2 + 1) := by
  have w : 2*p+1+p.choose 2 = (p+2).choose 2 := by rw [pair_count];omega
  rw [exact_mid (by omega)]
  refine lt_of_le_of_lt (upper (by omega) (by omega) w) ?_
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem endpoint (p : ℕ) : c (p+2) ((p+1).choose 2+1) = 1 :=
  linear (show p < p+1 by omega) (by rw [last_count];omega)

theorem jump_last (h : 1 ≤ p) :
    c (p+2) ((p+1).choose 2) < c (p+2) ((p+1).choose 2+1) := by
  have w : p+1+(p+1).choose 2 = (p+2).choose 2 := by rw [last_count,add_comm]
  rw [endpoint]
  refine lt_of_le_of_lt (upper (by omega) (by omega) w) ?_
  push_cast
  rw [div_lt_one (by positivity)]
  linarith
#print axioms exact_mid
#print axioms jump_mid
#print axioms endpoint
#print axioms jump_last
end Bounds667
