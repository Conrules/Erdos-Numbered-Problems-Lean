import ErdosGraph3.SquareThinPower

/-!
# A Ramsey exponent gives a lower bound for the local exponent

Use the lower witness n < R(C₄,K_{H+1}) and pass to logarithms.
The comparison works at the exponent itself in this direction.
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

lemma real_power (a : 0 < C) (t : 0 < u)
    (h : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ C * (H p q n:ℝ)^u) :
    1/u ≤ c p q := by
  have w : Tendsto (fun n : ℕ => 1/u - (log C / u)/log n) atTop (𝓝 (1/u)) := by
    simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero,sub_zero] using
      ((logs.inv_tendsto_atTop.const_mul (log C / u)).const_sub (1/u))
  refine lower_limit w ?_
  filter_upwards [eventually_gt_atTop 1] with n i
  have b : 1 < (n:ℝ) := by exact_mod_cast i
  have l := log_pos b
  have j : (0:ℝ) < H p q n := by exact_mod_cast H_pos i.le
  have r := log_le_log (zero_lt_one.trans b) (h n i.le)
  rw [log_mul a.ne' (by positivity),log_rpow j] at r
  rw [ratio,le_div_iff₀ l,sub_mul,div_mul_cancel₀ _ l.ne',one_div,inv_mul_eq_div,
    ← sub_div,div_le_iff₀ t]
  linarith only [r]

theorem Upper.lower (h : Upper u) (t : 0 < u) : 1/u ≤ c 4 3 := by
  obtain ⟨C,a,b⟩ := h.pos
  refine real_power (show 0 < C * (2:ℝ)^u by positivity) t fun n i => ?_
  have j : (1:ℝ) ≤ H 4 3 n := by exact_mod_cast H_pos i
  have v := (Nat.cast_le.mpr (ramsey_lower n).le).trans (b _ (Nat.succ_pos _))
  refine v.trans ?_
  rw [mul_assoc,← mul_rpow (by norm_num) (by positivity)]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ?_ t.le) a.le
  push_cast
  linarith only [j]
#print axioms real_power
#print axioms Upper.lower
end Bounds667.Square
