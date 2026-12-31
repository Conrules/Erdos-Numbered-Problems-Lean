import ErdosGraph3.BicliqueLowerUniform

/-!
# An asymptotic lower constant

For every c < 1/e², all sufficiently large square sizes n
require more than c n² 2ⁿ edges in a Ramsey host.
-/

noncomputable section
namespace Bounds560.Lower
open Finset SimpleGraph Filter Real Bounds560.Local
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {x y : V}
  {k m n : ℕ} {a b c r t u z : ℝ}

lemma log_small (p : 0 < a) : ∀ᶠ n : ℕ in atTop, 2+log (n:ℝ) ≤ a*n := by
  obtain ⟨m,h⟩ := exists_nat_gt ((1+log (2/a))/(a/2))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (1:ℕ)] with n e f
  have t : 0 < (n:ℝ) := by exact_mod_cast f
  have l := log_le_sub_one_of_pos (show 0 < (n:ℝ)/(2/a) by positivity)
  rw [log_div t.ne' (by positivity),div_div_eq_mul_div] at l
  have v := (div_lt_iff₀ (half_pos p)).mp (h.trans_le (Nat.cast_le.mpr e : (m:ℝ) ≤ n))
  linarith only [l,v]

theorem eventual (h : c < 1/exp 1^2) :
    ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^2 * 2^n < size n := by
  have a : 0 < 1-c*exp 1^2 := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mp h)
  filter_upwards [log_small a,eventually_ge_atTop (2:ℕ)] with n e i
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have g : c*exp 1^2 * (n:ℝ)^2 ≤ ((n:ℝ)-1)*((n:ℝ)-1-log n) := by
    linarith only [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg n),log_nonneg u]
  refine lt_of_le_of_lt ?_ (lower i)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left g
    (show 0 ≤ (2:ℝ)^n/exp 1^2 by positivity)).trans_eq ?_)
  · exact le_of_eq (by field_simp)
  ring
#print axioms log_small
#print axioms eventual
end Bounds560.Lower
