import ErdosGraph3.LocalBicliqueRate

/-!
# General exponent inequalities

Every admissible exponent bounds c from below. An exponent
strictly larger than 1/c gives a power bound in return.
-/

noncomputable section
namespace Bounds667.Pair
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Square (NoTri)
open scoped Classical

open Filter
open Bounds627.Scale (logs loglog)
open scoped Topology
variable {R : ℕ → ℕ} {k n m p q : ℕ} {a u v ε C : ℝ}

variable (P : Relation R p q)
include P

theorem Relation.forward (h : Rate R u) (t : 0 < u) : 1/u ≤ c p q := by
  obtain ⟨C,a,b⟩ := h.pos
  refine Square.real_power (show 0 < C * (2:ℝ)^u by positivity) t fun n i => ?_
  have j : (1:ℝ) ≤ H p q n := by exact_mod_cast H_pos i
  have v := (Nat.cast_le.mpr (P.lower n).le).trans (b _ (Nat.succ_pos _))
  refine v.trans ?_
  rw [mul_assoc,← mul_rpow (by norm_num) (by positivity)]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ?_ t.le) a.le
  push_cast
  linarith only [j]

theorem Relation.loss (b : u < c p q) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → n < R k → u < log k/log n := by
  obtain ⟨C,i,h⟩ := P.estimate
  obtain ⟨v,r,j⟩ := exists_between b
  filter_upwards [above j, (negligible _ (log C)).eventually (gt_mem_nhds r),
    eventually_ge_atTop 1,logs.eventually_ge_atTop 1] with n g w a l
  intro k t e
  have d : (0:ℝ) < k := by exact_mod_cast t
  have s : (0:ℝ) < H p q n := by exact_mod_cast H_pos a
  have f := log_le_log s (h n k a l t e)
  have z := zero_lt_one.trans_le l
  rw [log_mul (by positivity) d.ne',log_mul i.ne' z.ne'] at f
  have x : ratio p q n ≤ log k / log n + log C / log n + log (log n) / log n := by
    rw [ratio,← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [f]) z.le
  linarith only [g,x,w]

theorem Relation.inverse (a : 0 < u) (b : 1/u < c p q) : Rate R u := by
  have j : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → n < R k → (n:ℝ) < (k:ℝ)^u := by
    filter_upwards [P.loss b,eventually_gt_atTop 1] with n g l
    intro k t e
    have z := g k t e
    have d : (0:ℝ) < k := by exact_mod_cast t
    have f : (1:ℝ) < n := by exact_mod_cast l
    rw [div_lt_div_iff₀ a (log_pos f)] at z
    rw [← log_lt_log_iff (zero_lt_one.trans f) (by positivity),log_rpow d]
    linarith only [z]
  obtain ⟨N,h⟩ := eventually_atTop.1 j
  refine ⟨(N:ℝ)+2,fun k i => ?_⟩
  have t : 1 ≤ (k:ℝ)^u := one_le_rpow (by exact_mod_cast i) a.le
  have j : (N:ℝ)+2 ≤ ((N:ℝ)+2) * (k:ℝ)^u := le_mul_of_one_le_right (by positivity) t
  rcases le_or_gt (R k) N with l|l
  · have z : (R k:ℝ) ≤ N := by exact_mod_cast l
    exact (by linarith only [z] : (R k:ℝ) ≤ (N:ℝ)+2).trans j
  have w : 1 ≤ R k := by omega
  have v := h (R k - 1) (by omega) k i (by omega)
  rw [Nat.cast_sub w,Nat.cast_one] at v
  linarith only [v,t,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (zero_le_one.trans t)]
#print axioms Relation.forward
#print axioms Relation.loss
#print axioms Relation.inverse
end Bounds667.Pair
