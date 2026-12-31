import ErdosGraph3.ErdosRadoTransfer
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The upper half of Erdős 562

Every fixed uniformity at least three satisfies the asserted
linear upper bound. A finer bound compares directly to the
diagonal graph Ramsey function, with an absolute additive loss.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

open Filter Real Topology
variable {i j k m n r : ℕ} {x y a b d : ℝ}

open Asymptotics

lemma double_log (p : 3 ≤ k) :
    L 3 k ≤ 2 * log (R 2 k) + log (log 2 / 2) := by
  have a : 0 < R 2 k := (by omega : 0 < k).trans_le (size_le _ _)
  have b : 0 < R 3 k := (by omega : 0 < k).trans_le (size_le _ _)
  have h : (R 3 k:ℝ) ≤ (2:ℝ)^((R 2 k).choose 2) := by
    exact_mod_cast (target_mono (r := 3) (Nat.le_succ k)).trans (binomial (by decide) p)
  have u := log_le_log (by positivity) h
  have q : 0 < log 2 := log_pos (by norm_num)
  rw [log_pow,Nat.cast_choose_two] at u
  have v : log (R 3 k) ≤ (R 2 k:ℝ)^2 * (log 2/2) := by
    linarith only [u,mul_nonneg (Nat.cast_nonneg (α := ℝ) (R 2 k)) q.le]
  have w := log_le_log (positive 3 (by omega)) v
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at w
  exact w

theorem compare_graph (p : 3 ≤ r) (e : 0 < a) :
    ∀ᶠ k in atTop, L r k ≤ 2 * log (RamseyGaps.diag k) + log (3 * log 2 / 2) + a := by
  filter_upwards [transfer p e,eventually_ge_atTop (3:ℕ)] with k u h
  have q : 0 < log 2 := log_pos (by norm_num)
  rw [←graph_eq _ (by omega),mul_div_assoc,log_mul (by norm_num) (by positivity)]
  linarith only [u,double_log h]

theorem linear (p : 3 ≤ r) : ∀ᶠ k in atTop, L r k ≤ (2 * log 4) * k := by
  have g : log 3 + 1 ≤ 2 * log 4 := by
    have w : 3 * exp 1 ≤ 4^2 := by linarith only [exp_one_lt_three]
    have v := log_le_log (by positivity) w
    rw [log_mul (by norm_num) (by positivity),log_exp,log_pow,Nat.cast_ofNat] at v
    exact v
  filter_upwards [transfer p zero_lt_one,eventually_ge_atTop (3:ℕ)] with k u h
  linarith only [u,triple_log h,g]

theorem upper_562 (p : 3 ≤ r) :
    (fun k => log^[r-1] (R r k)) =O[atTop] (fun k : ℕ => (k:ℝ)) := by
  apply IsBigO.of_bound (2*log 4)
  filter_upwards [linear p,(L_top r).eventually (eventually_ge_atTop 0)] with k i j
  change ‖L r k‖ ≤ 2*log 4 * ‖(k:ℝ)‖
  rwa [Real.norm_of_nonneg j,Real.norm_of_nonneg (Nat.cast_nonneg _)]

#print axioms double_log
#print axioms compare_graph
#print axioms linear
#print axioms upper_562
end Bounds562.Rado
