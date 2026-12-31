import ErdosGraph3.HyperRamseySecond

/-!
# The entropy cost of a varying uniformity

For r proportional to k the number of variables in one event is
itself exponential in k. Bound its logarithm using the single atom
at r of the binomial law with parameter r/k.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

open Bounds563.Entropy

theorem price (pr : 0 < r) (h : r < k) :
    log (k.choose r) ≤ k * binEntropy ((r:ℝ)/k) := by
  let p := (r:ℝ)/k
  have pk := pr.trans h
  have c : 0 < (k:ℝ) := by positivity
  have v : 0 < p := by unfold p; positivity
  have i : p < 1 := (div_lt_one c).mpr (by exact_mod_cast h)
  have y := sub_pos.mpr i
  have b : 0 < k.choose r := Nat.choose_pos h.le
  have g : weight k p r ≤ 1 := by
    rw [← total k p]
    exact single_le_sum (s := range (k+1))
      (fun j _ => show 0 ≤ weight k p j by unfold weight; positivity)
      (mem_range.mpr (by omega : r < k+1))
  have l := log_nonpos (show 0 ≤ weight k p r by unfold weight; positivity) g
  rw [weight,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_sub h.le] at l
  change _ ≤ k * binEntropy p
  have q : (k:ℝ)*p = r := mul_div_cancel₀ _ c.ne'
  rw [log_form]
  linear_combination l + log p * q - log (1-p) * q

lemma stirling_credit (pt : 2 ≤ t) :
    1 ≤ log t/2 + log (2*π)/2 := by
  have a : (2:ℝ) ≤ t := by exact_mod_cast pt
  have l : exp 1 ^ 2 ≤ (t:ℝ) * (2*π) :=
    calc
      _ ≤ (3:ℝ)^2 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ ≤ 2 * (2*3:ℝ) := by norm_num
      _ ≤ _ := by gcongr; exact pi_gt_three.le
  have g := log_le_log (by positivity) l
  rw [log_pow,log_exp,log_mul (by linarith) (by positivity)] at g
  norm_num at g
  linarith only [g]

#print axioms price
#print axioms stirling_credit
end Bounds562
