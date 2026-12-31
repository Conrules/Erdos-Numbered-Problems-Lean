import ErdosGraph3.PlaneWeightsWalk
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Expanding the initial weight

After k steps the expected weight has a finite binomial
expansion. The statement uses arbitrary real terminal
weights and includes both ends of Pascal's recurrence.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

def coeff (β : ℝ) (k i : ℕ) : ℝ := (k.choose i : ℝ)*β^i*(1-β)^(k-i)

lemma left_end (β : ℝ) (k : ℕ) : coeff β (k+1) 0 = (1-β)*coeff β k 0 := by
  simp [coeff,pow_succ,mul_comm]

lemma right_end (β : ℝ) (k : ℕ) : coeff β k (k+1) = 0 := by
  simp [coeff]

lemma coefficient_step (β : ℝ) (k i : ℕ) :
    coeff β (k+1) (i+1) = (1-β)*coeff β k (i+1) + β*coeff β k i := by
  unfold coeff
  rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,pow_succ β]
  by_cases e : i < k
  · rw [show k-i = k-(i+1)+1 by omega,pow_succ]
    ring
  rw [Nat.choose_eq_zero_of_lt (by omega : k < i+1),Nat.cast_zero]
  ring

theorem expansion (β : ℝ) (k s : ℕ) (f : ℕ → ℝ) :
    walk β f k s = ∑ i ∈ range (k+1), coeff β k i * f (s+i) := by
  induction k generalizing s with
  | zero => simp [coeff,walk]
  | succ k ih =>
    have e : ∑ i ∈ range (k+1+1), coeff β (k+1) i * f (s+i) =
        (∑ i ∈ range (k+1), ((1-β)*(coeff β k (i+1) * f (s+(i+1))) +
          β*(coeff β k i * f (s+1+i)))) + (1-β)*(coeff β k 0 * f s) := by
      rw [sum_range_succ',left_end,Nat.add_zero,mul_assoc]
      refine congrArg (· + _) (sum_congr rfl (fun i _ => ?_))
      rw [coefficient_step,show s+(i+1)=s+1+i by omega]
      ring
    have b : (∑ i ∈ range (k+1), coeff β k i * f (s+i)) =
        ∑ i ∈ range (k+1+1), coeff β k i * f (s+i) := by
      rw [sum_range_succ _ (k+1),right_end,zero_mul,add_zero]
    rw [walk_add,ih,ih,e,sum_add_distrib,←mul_sum,←mul_sum,b,sum_range_succ']
    rw [Nat.add_zero,mul_add]
    exact add_right_comm _ _ _
#print axioms coefficient_step
#print axioms expansion
end Bounds1159.Greedy
