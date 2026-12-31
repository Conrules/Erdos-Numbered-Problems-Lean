import ErdosGraph3.CubeFibresPrime

/-!
# First and second coefficients of the construction

The optimizing proportion is 2√10−6. Write the leading
coefficient as β √(2+α), so the calculation with the
tangent to the square root uses just a quadratic relation
in α. The next coefficient comes from the deficit of edges
in the selected band.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

open Real
variable {r s x y a b d t R P N E : ℝ}

def alpha : ℝ := 2*√10-6
def beta : ℝ := (alpha+4)/9
def lead : ℝ := beta*√(2+alpha)
def nextTerm : ℝ := alpha*(1-alpha)/(2*(2+alpha)*√(√(2+alpha)))

lemma alpha_bounds : 3245/10000 < alpha ∧ alpha < 3246/10000 := by
  unfold alpha
  have a := sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have b := sqrt_nonneg 10
  constructor <;> nlinarith

lemma alpha_range : 0 < alpha ∧ alpha < 1/2 := by
  constructor <;> linarith [alpha_bounds]

lemma equation : alpha^2+12*alpha = 4 := by
  unfold alpha
  linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]

lemma beta_range : 0 < beta ∧ beta < 1 := by
  unfold beta
  constructor <;> linarith [alpha_range]

lemma lead_pos : 0 < lead := by
  have := beta_range.1
  have := alpha_range.1
  unfold lead
  positivity

lemma lead_eval : lead = √((40*√10-112)/27) := by
  rw [← Real.sqrt_sq lead_pos.le]
  congr 1
  rw [lead,mul_pow,sq_sqrt (by have := alpha_range.1; positivity)]
  unfold beta
  have s : 2*√10 = alpha+6 := by unfold alpha; ring
  linear_combination (alpha-2)/81*equation - 20/27*s

lemma lead_lower : 732603/1000000 < lead := by
  rw [lead_eval]
  have t : 316227766/100000000 < √10 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 10),sqrt_nonneg 10]
  apply lt_sqrt_of_sq_lt
  linarith

lemma next_eval :
    nextTerm * (2+alpha) * √(√(2+alpha)) = alpha*(1-alpha)/2 := by
  have := alpha_range.1
  unfold nextTerm
  field_simp

lemma next_lower : 38/1000 < nextTerm := by
  have a := alpha_bounds.1
  have b := alpha_bounds.2
  have c : √(2+alpha) ≤ 1525/1000 := by
    nlinarith [sq_sqrt (by linarith : 0 ≤ 2+alpha),sqrt_nonneg (2+alpha)]
  have e : √(√(2+alpha)) ≤ 1236/1000 := by
    nlinarith [sq_sqrt (sqrt_nonneg (2+alpha)),sqrt_nonneg (√(2+alpha))]
  unfold nextTerm
  have h := alpha_range.1
  apply (lt_div_iff₀ (by positivity)).mpr
  have l := mul_le_mul (show 2+alpha ≤ 2325/1000 by linarith)
    e (sqrt_nonneg _) (by norm_num)
  nlinarith

#print axioms alpha_bounds
#print axioms equation
#print axioms lead_eval
#print axioms lead_lower
#print axioms next_eval
#print axioms next_lower
end Bounds576
