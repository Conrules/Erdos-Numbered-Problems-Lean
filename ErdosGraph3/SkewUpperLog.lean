import ErdosGraph3.SkewBalanceFinite
import ErdosGraph3.GapSpencerFactorial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Taking logarithms in the local criterion

Stirling's lower bound retains the half logarithm. The factor m−2
is what yields the constant −1 after inversion.
-/

noncomputable section
namespace Bounds563.Upper
open Finset Real Filter Bounds563.Entropy Bounds563.Balance
open scoped Classical

variable {m n k b d : ℕ} {α p q c A D u v x y z r ε : ℝ}

def fits (r x y : ℝ) : Prop :=
  3 + 3/2 * log y ≤ (y-2)*(log y - x - 1 + (y+1)*r/2)

lemma logarithm (k : 3 ≤ m) (h : fits (rate α) x m) :
    1 + 2*log m + ((m:ℝ)-2)*x - log ((m-2).factorial:ℝ) ≤ (m.choose 2:ℝ)*rate α := by
  have g : 0 ≤ log (2*π) := log_nonneg (by linarith only [pi_gt_three])
  rw [Nat.cast_choose_two]
  unfold fits at h
  linarith only [RamseyGaps.Spencer.shift_factorial k,h,g,rate_nn α]

lemma power (k : 3 ≤ m) (p : 0 < n) (h : fits (rate α) (log n) m) :
    exp 1 * (m:ℝ)^2 * ((n:ℝ)^(m-2)/(↑(m-2).factorial:ℝ)) ≤
      exp (m.choose 2 * rate α) := by
  have e : 0 < m := by omega
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_pow,log_div (by positivity) (by positivity),log_pow,log_exp,
    Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat]
  linarith only [logarithm k h]

theorem finite (a : 0 ≤ α) (q : α ≤ 1/2) (k : 3 ≤ m) (p : 0 < n)
    (h : fits (rate α) (log n) m) : F n α ≤ m := by
  apply finite_upper a q k
  have t : 2*(m.choose 2:ℝ) ≤ (m:ℝ)^2 := by
    rw [Nat.cast_choose_two]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have g : ((n-2).choose (m-2):ℝ) ≤ (n:ℝ)^(m-2)/(↑(m-2).factorial:ℝ) := by
    refine (Nat.choose_le_pow_div _ _).trans ?_
    gcongr
    exact Nat.sub_le _ _
  refine le_trans ?_ (power k p h)
  rw [show 2*exp 1*(m.choose 2:ℝ) = exp 1*(2*(m.choose 2:ℝ)) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left t (exp_pos 1).le) g (by positivity)
    (by positivity)
#print axioms logarithm
#print axioms power
#print axioms finite
end Bounds563.Upper
