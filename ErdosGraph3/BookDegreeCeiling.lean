import ErdosGraph3.BookDegreeFinite
import ErdosGraph3.RatioScaleLimits

/-!
# Choosing the integer scale

Divide by log k − log log k − log 4 and round up. This works
as soon as the denominator is positive and log k is at least one.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

open Bounds87 (graphRamsey)
open Filter
open scoped Topology
variable {k t m : ℕ} {ε : ℝ}

def scale (k : ℕ) := log k - log (log k) - log 4
def index (k : ℕ) := ⌈(k:ℝ) / scale k⌉₊

lemma log_bounds (u : 1 ≤ log k) (a : 0 < scale k) :
    (k:ℝ) ≤ index k * log (((index k:ℝ)+2)/4) := by
  have l : 0 < log k := zero_lt_one.trans_le u
  have p : (0:ℝ) < k := by
    by_contra! i
    have b := le_antisymm i (Nat.cast_nonneg _)
    norm_num [b] at u
  have v : scale k ≤ log k := by
    unfold scale
    linarith only [log_nonneg u,log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
  have w := Nat.le_ceil ((k:ℝ)/scale k)
  have z : (k:ℝ)/log k ≤ index k := (div_le_div_of_nonneg_left p.le a v).trans w
  refine ((div_le_iff₀ a).mp w).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [scale,log_div (by positivity) (by norm_num),← log_div p.ne' l.ne']
  gcongr
  all_goals first | positivity | linarith only [z]

theorem index_ok (u : 1 ≤ log k) (a : 0 < scale k) :
    2 ≤ index k := by
  have h := log_bounds u a
  by_contra! e
  have b : (index k:ℝ)+2 ≤ 4 := by
    linarith only [show (index k:ℝ) < 2 by exact_mod_cast e]
  have f := log_nonpos (show 0 ≤ ((index k:ℝ)+2)/4 by positivity)
    ((div_le_one (by norm_num : (0:ℝ) < 4)).mpr b)
  have i : (k:ℝ) ≤ 0 := h.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) f)
  have z := le_antisymm i (Nat.cast_nonneg _)
  norm_num [z] at u
#print axioms log_bounds
#print axioms index_ok
end Bounds159.Weight
