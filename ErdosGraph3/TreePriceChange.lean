import ErdosGraph3.TreePriceCost

/-!
# The two bounds on the change in the comparison function

The linear term has slope one plus the signed bias. A small
child gives a strictly stronger bound than this tangent term.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

variable {A B : ℝ}

lemma small_change (h : 1 ≤ A-l) (v : 1/2 ≤ l) (d : ℝ) :
    curve (A-l) (d+l) - curve A d ≤ -(1+bias A d+30*width A (bias A d))*l := by
  have g := change_bound (by linarith : 0 < A) (by linarith : 0 < A-l) d
  rw [mul_div_right_comm _ l (A-l)] at g
  have t := thin h v (bias A d)
  rw [show 30/(100000*A) = 30*(1/(100000*A)) by ring] at t
  rw [width]
  linarith only [g,mul_le_mul_of_nonneg_right t (show 0 ≤ l by linarith)]

lemma large_change (h : 1 ≤ A-l) (p : 0 ≤ l) (v : l ≤ 1) (d : ℝ) :
    curve (A-l) (d+l) - curve A d ≤ -(1+bias A d-2*width A (bias A d))*l := by
  have g := change_bound (by linarith : 0 < A) (by linarith : 0 < A-l) d
  rw [mul_div_right_comm _ l (A-l)] at g
  have t := thick h p v (bias A d)
  rw [show 2/(100000*A) = 2*(1/(100000*A)) by ring] at t
  rw [width]
  linarith only [g,mul_le_mul_of_nonneg_right t p,mul_nonneg (sq_nonneg (bias A d)) p]

theorem ratio (p : 0 < x) (q : x ≤ 1) (v : 1 ≤ A+log x) (d : ℝ) :
    Control (bias A d) (width A (bias A d)) x
      (exp (curve (A+log x) (d-log x)) / exp (curve A d)) := by
  have h : 1 ≤ A - (-log x) := by linarith
  refine ⟨p,?_,?_⟩
  · intro s
    have r := small_change h (by linarith only [small_log p s] : 1/2 ≤ -log x) d
    rw [sub_neg_eq_add,←sub_eq_add_neg] at r
    unfold gain
    rw [←log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_exp,log_exp,log_mul p.ne' (by positivity),log_exp]
    linarith only [r]
  intro s
  have t := log_le_log (by norm_num : (0:ℝ) < 1/2) s
  rw [one_div,log_inv] at t
  have r := large_change h (neg_nonneg.mpr (log_nonpos p.le q))
    (by linarith only [t,half_log.2]) d
  rw [sub_neg_eq_add,←sub_eq_add_neg] at r
  rw [←log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_exp,log_exp,log_mul p.ne' (by positivity),log_exp]
  linarith only [r]

#print axioms small_change
#print axioms large_change
#print axioms ratio
end Bounds564.Profile
