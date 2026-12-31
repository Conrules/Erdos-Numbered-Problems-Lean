import ErdosGraph3.BicliqueLowerSmall

/-!
# A uniform constant for every n ≥ 6

For the range of the Erdős–Rousseau inequality in problem 560,
the lower constant 1/11 suffices. For large n the logarithmic
estimate in BicliqueLowerHost gives the better constant.
-/

noncomputable section
namespace Bounds560.Lower
open Finset SimpleGraph Filter Real Bounds560.Local
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {x y : V}
  {k m n : ℕ} {a b c r t u z : ℝ}

lemma log_large (h : 14 ≤ t) : log t ≤ t/5 := by
  have p : 0 < t := by linarith
  have j := log_le_sub_one_of_pos (show 0 < t/14 by positivity)
  rw [log_div p.ne' (by norm_num)] at j
  have l : log 14 ≤ 4*log 2 := by
    have f := log_le_log (by norm_num : (0:ℝ) < 14)
      (show (14:ℝ) ≤ 2^4 by norm_num)
    simpa only [log_pow,Nat.cast_ofNat] using f
  linarith only [j,h,l,log_two_lt_d9]

lemma large (h : 14 ≤ t) :
    exp 1^2/11 * t^2 ≤ (t-1)*(t-1-log t) := by
  have l : exp 1^2 ≤ 7.4 := by
    linarith only [pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2]
  have v := log_large h
  have f := mul_le_mul (show 13*t/14 ≤ t-1 by linarith only [h])
    (show 51*t/70 ≤ t-1-log t by linarith only [h,v]) (by linarith only [h])
    (by linarith only [h])
  linarith only [f,mul_le_mul_of_nonneg_right l (sq_nonneg t),sq_nonneg t]

theorem uniform (p : 6 ≤ n) :
    (1/11:ℝ) * (n:ℝ)^2 * 2^n < size n := by
  rcases le_or_gt n 13 with h|h
  · exact small p h
  refine lt_of_le_of_lt ?_ (lower (show 2 ≤ n by omega))
  have l := large (show 14 ≤ (n:ℝ) by exact_mod_cast (show 14 ≤ n by omega))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left l
    (show 0 ≤ (2:ℝ)^n/exp 1^2 by positivity)).trans_eq ?_)
  · exact le_of_eq (by field_simp)
  ring
#print axioms log_large
#print axioms large
#print axioms uniform
end Bounds560.Lower
