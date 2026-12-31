import ErdosGraph3.SkewUpperRemainder

/-!
# A second-order upper bound for Erdős 563

At fixed α below 1/2, write A = 2/(log 2 − H(α)). The rounded
estimate has a −1 inside the ceiling. The unrounded upper bound
absorbs the ceiling and keeps the constant A(1−log A).
-/

noncomputable section
namespace Bounds563.Upper
open Finset Real Filter Bounds563.Entropy Bounds563.Balance
open scoped Classical

variable {m n k b d : ℕ} {α p q c A D u v x y z r ε : ℝ}

lemma logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem rounded (a : 0 ≤ α) (b : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, F n α ≤ ⌈point (coeff α) (log n)⌉₊ := by
  have v : 0 < coeff α := by linarith only [(coef a b).1]
  filter_upwards [eventually_gt_atTop 0,logs.eventually (eventually_regular v)] with n i j
  exact by_ceiling a b i j

theorem second_order (a : 0 ≤ α) (b : α < 1/2) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (F n α:ℝ) < coeff α * (log n - log (log n) + 1 - log (coeff α)) + ε := by
  have w := (coef a b).1
  have v : 0 < coeff α := by linarith
  filter_upwards [rounded a b,logs.eventually (eventually_regular v),
    logs.eventually ((vanishes v).eventually (gt_mem_nhds u))] with n i j k
  have h := (sizes w j).2.1
  have l := lt_of_le_of_lt (Nat.cast_le.mpr i : (F n α:ℝ) ≤ _) (Nat.ceil_lt_add_one
    (by linarith only [h] : 0 ≤ point (coeff α) (log n)))
  rw [point,log_mul v.ne' j.1.ne'] at l
  linarith only [l,k]

theorem upper (a : 0 ≤ α) (b : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, (F n α:ℝ) < 2/rate α * log n := by
  have h := (coef a b).1
  have v : 0 < coeff α := by linarith
  filter_upwards [second_order a b (show (0:ℝ) < 1 by norm_num),
      (tendsto_log_atTop.comp logs).eventually_ge_atTop 2] with n i j
  change 2 ≤ log (log n) at j
  change (F n α:ℝ) < coeff α * log n
  linarith only [i,h,mul_le_mul_of_nonneg_left j v.le,
    mul_nonneg v.le (log_nonneg (by linarith : 1 ≤ coeff α))]
#print axioms rounded
#print axioms second_order
#print axioms upper
end Bounds563.Upper
