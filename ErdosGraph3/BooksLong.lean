import ErdosGraph3.BooksStretch
import ErdosGraph3.BooksLogUnits

/-!
# Fixed-ratio intervals with a logarithmic gap

For every a in (1,2), p > 1 and C > 0, infinitely many intervals
[x,a x] have gap(y,2) > C F(y,2)/(log x)^p at *every* order y.
The claim at y is about the original two consecutive thresholds.
-/

noncomputable section
namespace Bounds600
open Real Filter
variable {n r : ℕ}

theorem gap_cast (n r : ℕ) :
    (gap n r:ℝ) = (threshold n (r+1):ℝ) - threshold n r := by
  have v : threshold n r ≤ threshold n (r+1) := by
    rw [threshold_eq,threshold_eq]
    exact Nat.succ_le_succ (F_mono n (Nat.le_succ _))
  exact Nat.cast_sub v

theorem F_cast (n r : ℕ) : (F n r:ℝ) = (threshold n r:ℝ)-1 := by
  rw [threshold_eq]
  push_cast
  ring

theorem stretch_log {p a C : ℝ} (lo : 1 < a) (hi : a < 2) (hp : 1 < p) (hc : 0 < C) :
    ∃ᶠ x : ℕ in atTop, ∀ y : ℕ, x ≤ y → (y:ℝ) ≤ a*x →
      C*((threshold y 2:ℝ)-1)/(log x)^p <
        (threshold y 3:ℝ) - threshold y 2 := by
  let b := fun x => C*unitLog p x
  have hs : Summable fun i : ℕ => b i / i := by
    simpa only [b,mul_div_assoc] using (log_series hp).mul_left C
  apply (stretch lo hi (fun i => mul_nonneg hc.le (unit_nonneg _ i)) hs).mono
  intro x h y le ub
  have w := h y le (Nat.le_floor ub)
  rw [gap_cast,F_cast] at w
  unfold unitLog at w
  convert w using 1
  ring

#print axioms stretch_log
end Bounds600
