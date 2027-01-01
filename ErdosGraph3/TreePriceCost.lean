import ErdosGraph3.TreePriceCurve

/-!
# Comparing the curvature and logarithmic terms

When a proportion is at most one half, either the exact curvature
term absorbs the logarithmic cost, or the signed bias alone is
large enough. The complementary range needs only the elementary
upper bound for the cost.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

variable {A B : ℝ}

lemma thin (p : 1 ≤ A-l) (q : 1/2 ≤ l) (z : ℝ) :
    (1/100000-(1+200*z)^2*l/400)/(A-l)+30/(100000*A) ≤ 70*z^2 := by
  have a : 0 < A-l := by linarith
  have b : 0 < A := by linarith
  rcases le_total (-(1/400)) z with h|h
  · have v : (1/2:ℝ)^2 ≤ (1+200*z)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have u := mul_le_mul v q (by norm_num) (sq_nonneg _)
    have t : (1/100000-(1+200*z)^2*l/400)/(A-l) ≤ -(30/100000)/(A-l) :=
      div_le_div_of_nonneg_right (by linarith only [u]) a.le
    have g : 30/(100000*A) ≤ (30/100000)/(A-l) := by
      field_simp
      linarith
    rw [neg_div] at t
    linarith only [t,g,sq_nonneg z]
  have t : (1/100000-(1+200*z)^2*l/400)/(A-l) ≤ 1/100000 := by
    rw [div_le_iff₀ a]
    have j : 0 ≤ (1+200*z)^2*l := mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [j,p]
  have v : 30/(100000*A) ≤ 30/100000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have g : (1/400:ℝ)^2 ≤ z^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/400),abs_of_nonpos (by linarith : z ≤ 0)]
    linarith)
  linarith only [t,v,g]

lemma thick (p : 1 ≤ A-l) (q : 0 ≤ l) (r : l ≤ 1) (z : ℝ) :
    (1/100000-(1+200*z)^2*l/400)/(A-l) ≤ 2/(100000*A) := by
  have a : 0 < A-l := by linarith
  have b : 0 < A := by linarith
  refine le_trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) a.le) ?_
  field_simp
  linarith

#print axioms thin
#print axioms thick
end Bounds564.Profile
