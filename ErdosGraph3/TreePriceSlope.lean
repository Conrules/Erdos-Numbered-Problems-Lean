import ErdosGraph3.TreePriceModulus

/-!
# Uniform error bounds for a biased split

The signed bias z and the common correction w change at every
node of the recurrence. We use only the four inequalities below
until the final choice of the comparison function.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

structure Tilt (z w : ℝ) : Prop where
  size : |z| ≤ 1/200
  pos : 0 < w
  tiny : w ≤ 1/25000
  quadratic : z^2 ≤ w

lemma Tilt.flip (h : Tilt z w) : Tilt (-z) w :=
  ⟨by rw [abs_neg]; exact h.size,h.pos,h.tiny,by rw [neg_sq]; exact h.quadratic⟩

lemma exp_upper (h : t ≤ 1/2) : exp t ≤ 1+t+2*t^2 := by
  have a : 0 < 1-t := by linarith
  have b : 1-t ≤ exp (-t) := by linarith only [add_one_le_exp (-t)]
  rw [exp_neg,le_inv_comm₀ a (exp_pos _)] at b
  refine b.trans ?_
  rw [inv_le_iff_one_le_mul₀ a]
  linarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]

lemma Tilt.error (h : Tilt z w) (a : p^2 ≤ w) (b : |q| ≤ 12*w) :
    2*(p-q)^2 ≤ 5*w := by
  have v := (sq_le_sq.mpr (show |q| ≤ |12*w| from b.trans (le_abs_self _)))
  have t := mul_le_mul_of_nonneg_right h.tiny h.pos.le
  linarith only [v,t,a,sq_nonneg (p+q),h.pos]

lemma Tilt.first_order (h : Tilt z w) (a : 0 ≤ t) (b : t ≤ 1) :
    exp (z*t-12*w) ≤ 1+z*t-7*w := by
  have g : (z*t)^2 ≤ w := by
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ a b)).trans h.quadratic
  have j : 0 ≤ 12*w := by linarith only [h.pos]
  have l : z*t ≤ 1/200 := (mul_le_mul_of_nonneg_right
    (le_trans (le_abs_self _) h.size) a).trans (by linarith)
  have k := h.error g (le_of_eq (abs_of_nonneg j))
  linarith only [exp_upper (show z*t-12*w ≤ 1/2 by linarith),k]

#print axioms exp_upper
#print axioms Tilt.error
#print axioms Tilt.first_order
end Bounds564.Profile
