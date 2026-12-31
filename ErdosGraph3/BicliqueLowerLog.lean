import ErdosGraph3.BicliqueLowerPower
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An elementary logarithmic correction

The root bound implies an explicit inequality with the
factor (n−1)(n−1−log n), valid for every n ≥ 2.
-/

noncomputable section
namespace Bounds560.Lower
open Finset SimpleGraph Filter Real Bounds560.Local
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {x y : V}
  {k m n : ℕ} {a b c r t u z : ℝ}

lemma log_loss (p : 0 < k) :
    - log ((k:ℝ)+1) ≤ k * rebate k := by
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast p
  have a : 0 < (k:ℝ) := by positivity
  have j : exp 1 * ((k:ℝ)+1) ≤ 2*π*k := by
    linarith only [h,mul_le_mul_of_nonneg_right exp_one_lt_three.le
      (show 0 ≤ (k:ℝ)+1 by positivity),mul_le_mul_of_nonneg_right pi_gt_three.le a.le]
  rw [rebate,mul_div_cancel₀ _ a.ne',←Real.log_inv]
  apply log_le_log (by positivity)
  rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right j (show 0 ≤ (k:ℝ)+1 by positivity)]

def main (n : ℕ) : ℝ := 2^n / exp 1^2 * ((n:ℝ)-1) * ((n:ℝ)-1-log n)

theorem compare (p : 0 < k) : 2*main (k+1) ≤ bound k := by
  have u : (k:ℝ)-log ((k:ℝ)+1) ≤ k*exp (rebate k) := by
    linarith only [log_loss p,mul_le_mul_of_nonneg_left (add_one_le_exp (rebate k))
      (Nat.cast_nonneg k)]
  unfold main bound
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,pow_succ (2:ℝ) (k+1)]
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ 2 * (2:ℝ)^(k+1)/exp 1^2 * k by positivity)
  rw [div_pow]
  simp only [div_eq_mul_inv] at v ⊢
  linarith only [v]

lemma invert (h : 2 ≤ n) (p : 0 ≤ t) (l : target n < exp 1*(n:ℝ)^2*t^(n-1)) :
    2*main n < t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have i : 0 < k := by omega
  rw [Nat.succ_sub_one,Nat.cast_succ] at l
  refine (compare i).trans_lt (lt_of_not_ge fun w => ?_)
  exact ((power i).trans_lt l).not_ge
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p w _) (by positivity))
#print axioms log_loss
#print axioms compare
#print axioms invert
end Bounds560.Lower
