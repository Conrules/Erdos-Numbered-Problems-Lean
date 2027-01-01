import ErdosGraph3.SquareThinForward

/-!
# Removing a logarithmic factor at the exponent level

The strict gap between 1/u and c(4,3) absorbs both the constant
and the logarithmic loss of the switching argument.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

open Filter
open Bounds627.Scale (logs loglog)
open scoped Topology
variable {k n m p q : ℕ} {a u v ε C : ℝ}

lemma estimate' (e : n < R4 k) (a : 1 ≤ n) (l : 1 ≤ log n) (t : 1 ≤ k) :
    (H 4 3 n:ℝ) ≤ penalty * log n * k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine (estimate e a l).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) ?_)
  exact mul_nonneg penalty_pos.le (zero_le_one.trans l)

theorem log_transfer (e : n < R4 k) (a : 1 ≤ n) (l : 1 ≤ log n) (t : 1 ≤ k) :
    ratio 4 3 n ≤ log k / log n + log penalty / log n + log (log n) / log n := by
  have b : (0:ℝ) < k := by exact_mod_cast t
  have h : (0:ℝ) < H 4 3 n := by exact_mod_cast H_pos a
  have g := log_le_log h (estimate' e a l t)
  have i := penalty_pos
  have j := zero_lt_one.trans_le l
  rw [log_mul (by positivity) b.ne',log_mul i.ne' j.ne'] at g
  rw [ratio,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [g]) j.le

theorem eventually_below (a : 0 < u) (b : 1/u < c 4 3) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → n < R4 k → (n:ℝ) < (k:ℝ)^u := by
  obtain ⟨v,i,j⟩ := exists_between b
  filter_upwards [above j, (negligible _ (log penalty)).eventually (gt_mem_nhds i),
    eventually_ge_atTop 1,logs.eventually_ge_atTop 1] with n g w l r
  intro k t e
  have s := log_transfer e l r t
  have z : 1/u < log k / log n := by linarith only [g,w,s]
  have d : (0:ℝ) < k := by exact_mod_cast t
  have f : (0:ℝ) < n := by exact_mod_cast l
  rw [div_lt_div_iff₀ a (zero_lt_one.trans_le r)] at z
  rw [← log_lt_log_iff f (by positivity),log_rpow d]
  linarith only [z]
#print axioms estimate'
#print axioms log_transfer
#print axioms eventually_below
end Bounds667.Square
