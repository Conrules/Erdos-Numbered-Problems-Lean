import ErdosGraph3.SkewUpperSecond
import ErdosGraph3.SkewRampDual
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two sides of the estimate near one half

For each fixed positive c below 4/3, the normalized threshold
is eventually between c and 4 in the indicated order of limits.
No convergence of the threshold divided by log n is assumed.
-/

noncomputable section
namespace Bounds563.Upper
open Finset Real Filter Bounds563.Entropy Bounds563.Balance
open scoped Classical

variable {m n k b d : ℕ} {α p q c A D u v x y z r ε : ℝ}

open scoped Topology

lemma rate_lower (a : 0 ≤ α) (b : α < 1/2) : (1-2*α)^2 ≤ 2*rate α := by
  rcases a.eq_or_lt with h|h
  · rw [←h]
    norm_num [rate]
    linarith only [log_two_gt_d9]
  have w := Taylor.quadratic (show 0 ≤ 1-2*α by linarith) (by linarith)
  rw [show Taylor.tol (1-2*α) = α by unfold Taylor.tol;ring] at w
  linarith only [w]

theorem normalized (a : 0 ≤ α) (b : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, (1-2*α)^2 * (F n α:ℝ) < 4*log n := by
  have r := rate_pos b
  filter_upwards [upper a b] with n h
  have l := mul_lt_mul_of_pos_left h r
  rw [←mul_assoc,mul_div_cancel₀ _ r.ne'] at l
  linarith only [l,mul_le_mul_of_nonneg_right (rate_lower a b)
    (Nat.cast_nonneg (α := ℝ) (F n α))]

theorem interval (p : 0 < c) (h : c < 4/3) :
    ∀ᶠ α : ℝ in 𝓝[<] (1/2:ℝ), ∀ᶠ n : ℕ in atTop,
      c * log n < (1-2*α)^2 * (F n α:ℝ) ∧
      (1-2*α)^2 * (F n α:ℝ) < 4 * log n := by
  have w : ∀ᶠ α in 𝓝[<] (1/2:ℝ), 0 < α :=
    (show ∀ᶠ α in 𝓝 (1/2:ℝ), 0 < α from lt_mem_nhds
      (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [w,Ramp.near_half p h,eventually_mem_nhdsWithin] with α a j v
  exact j.and (normalized a.le v)
#print axioms rate_lower
#print axioms normalized
#print axioms interval
end Bounds563.Upper
