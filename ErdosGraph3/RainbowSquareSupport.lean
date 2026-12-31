import ErdosGraph3.RainbowSquareProfile

/-!
# A linear lower bound for the lost cells

At the final step keep the actual shape of the rectangle
outside each colour square. The polynomial inequality
below saves a small positive margin at density 7/12.
The squared factors certify it on the entire unit interval.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

def slope (x : ℝ) := advance x (profile 0 (1-x))

def supporting (x : ℝ) := 109/200*x - 13469/180000

lemma slope_nn {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) : 0 ≤ slope x := by
  have a := profile_range le_rfl (by norm_num) (1-x) (by linarith) (by linarith)
  exact (advance_range p q a.1 a.2).1

set_option maxHeartbeats 500000 in
lemma support {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) :
    (1+slope x)*supporting x ≤ (1+slope x)*x^2/2 + slope x*x*(1-x) := by
  have d := sq_nonneg (x-7/12)
  unfold slope supporting advance profile
  linarith only [d,sq_nonneg (x-7/12-1/1000),mul_nonneg p d,
    mul_le_mul_of_nonneg_right (pow_le_one₀ p q (n := 2)) d,
    mul_le_mul_of_nonneg_right (pow_le_one₀ p q (n := 3)) d]

lemma supporting_at : supporting (7/12) = (7/12)*(1-7/12) + 1/30000 := by
  norm_num [supporting]

#print axioms slope_nn
#print axioms support
#print axioms supporting_at
end Bounds810
