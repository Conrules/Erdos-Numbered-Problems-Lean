import ErdosGraph3.PlaneWeightsSum
import ErdosGraph3.PlaneWeightsTilt

/-!
# Initial weight after the Bernoulli steps

Apply the tilted atom bound at every possible load and
sum against the decaying profile. The extra factor y
can be of order the square root of the mean.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

theorem walk_bound (a : 0 ≤ β) (b : β ≤ 1) (v : 0 < y)
    (r : y^2 ≤ k*β*exp (1+β)) (H : ℕ) :
    exp H * y * walk β (seed H) k 0 ≤ 8 * exp (1+k*β*exp (1+β)-k*β) := by
  rw [expansion,mul_sum]
  simp only [Nat.zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (profile_sum H k) (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have l := tilted_peak a b (Nat.le_of_lt_succ (mem_range.mp hi)) v r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (profile_nn H i))
  have e : exp ((H:ℝ)-i) * exp i = exp H := by rw [←exp_add,sub_add_cancel]
  unfold profile
  apply le_of_eq
  rw [← e]
  ring
#print axioms walk_bound
end Bounds1159.Greedy
