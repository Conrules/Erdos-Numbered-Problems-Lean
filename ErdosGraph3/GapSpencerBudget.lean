import ErdosGraph3.GapSpencerFactorial

/-!
# Verification of the finite local-lemma criterion

Exponentiate the logarithmic estimate and compare with
the exact number of k-sets through a given edge.
-/

noncomputable section
namespace RamseyGaps.Spencer
open Finset Filter Real
open scoped Classical

variable {k l m n N : ℕ} {x t y u a b : ℝ}

lemma power_budget (p : 3 ≤ k) (l : 4 ≤ x) (r : x < k)
    (c : correction k ≤ x) :
    exp 1 * (k:ℝ)^2 * ((scale k * (k-x))^(k-2)/(↑(k-2).factorial:ℝ)) ≤
      2^(k.choose 2) := by
  have a := scale_pos k
  have z := sub_pos.mpr r
  have e : 0 < k := by omega
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_pow,log_div (by positivity) (by positivity),log_pow,log_pow,
    Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_ofNat]
  linarith only [cost p l r c]

theorem criterion (p : 3 ≤ k) (l : 4 ≤ x) (r : x < k) (c : correction k ≤ x)
    (a : ((N-2:ℕ):ℝ) ≤ scale k * (k-x)) : N < diag k := by
  have q : 1 ≤ k.choose 2 := Nat.choose_pos (by omega)
  have d : 2*(k.choose 2:ℝ) ≤ (k:ℝ)^2 := by
    rw [Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have u : ((N-2).choose (k-2):ℝ) ≤
      (scale k * (k-x))^(k-2)/(↑(k-2).factorial:ℝ) := by
    refine (Nat.choose_le_pow_div _ _).trans ?_
    gcongr
  apply Local.spencer p
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [←pow_succ',Nat.sub_add_cancel q]
  refine le_trans ?_ (power_budget p l r c)
  rw [show 2*(exp 1*(k.choose 2:ℝ)*((N-2).choose (k-2):ℝ)) =
    exp 1*(2*(k.choose 2:ℝ))*((N-2).choose (k-2):ℝ) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left d (exp_pos 1).le) u (by positivity)
    (by positivity)
#print axioms power_budget
#print axioms criterion
end RamseyGaps.Spencer
