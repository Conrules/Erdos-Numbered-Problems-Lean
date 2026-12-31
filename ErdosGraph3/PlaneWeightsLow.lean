import ErdosGraph3.PlaneWeightsCap

/-!
# A small starting value for each block

Take y to be the square root of the mean and combine
the binomial atom estimate with the selected cap.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

lemma low_start (p : 1 ≤ x) (a : 0 ≤ β) (b : β ≤ 1/2)
    (e : k*β = log x+4) (c : (log x+4)*β ≤ 1/100) (h : target x ≤ H) :
    16*x*walk β (seed H) k 0 ≤ 1 := by
  have u : 0 < x := by linarith
  have t := log_nonneg p
  let y := exp (log (log x+4)/2)
  have v : 0 < y := exp_pos _
  have r : y^2 ≤ k*β*exp (1+β) := by
    unfold y
    rw [sq,←exp_add,add_halves,exp_log (by positivity),e]
    apply le_mul_of_one_le_right (by positivity)
    linarith only [a,add_one_le_exp (1+β)]
  have w := walk_bound a (by linarith) v r H
  have z := cap_bound p a b e c h
  change _ ≤ exp H * y at z
  apply le_of_mul_le_mul_left _ (show 0 < exp H * y by positivity)
  linarith only [z,mul_le_mul_of_nonneg_left w u.le]
#print axioms low_start
end Bounds1159.Greedy
