import ErdosGraph3.TreePriceSlope

/-!
# A lower bound on the deficit of the larger part

For x ≤ 1/2 the increase available on the small part x is
constrained by a loss of x times an explicit exponential factor
on its complement.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

lemma Tilt.quadratic_control (h : Tilt z w) (a : -1 ≤ t) (b : t ≤ 0) :
    exp ((z-2*w)*t) ≤ 1 + (z-7*w)*t := by
  have p := h.pos
  have l := h.error h.quadratic (show |2*w| ≤ 12*w by
    rw [abs_of_nonneg (by linarith)]
    linarith)
  have v : (z-2*w)*t ≤ 1/2 := by
    have r : -(1/2) ≤ z-2*w := by linarith only [(abs_le.mp h.size).1,h.tiny]
    linarith only [a,mul_le_mul_of_nonpos_right r b]
  have g : t^2 ≤ -t := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t+1 by linarith) b]
  linarith only [exp_upper v,mul_le_mul_of_nonneg_right l (sq_nonneg t),
    mul_le_mul_of_nonneg_left g p.le]

lemma Tilt.deficit (h : Tilt z w) (p : 0 < x) (q : x ≤ 1/2) :
    (1-x) * exp ((z-2*w)*log (1-x)) ≤ 1 - x * exp (z*eta x-12*w) := by
  obtain ⟨a,b⟩ := complement_log p q
  obtain ⟨j,k⟩ := eta_range p q
  have t := h.quadratic_control a (by linarith : log (1-x) ≤ 0)
  have l := h.first_order j k
  have e : x * eta x = -(1-x)*log (1-x) := mul_div_cancel₀ _ p.ne'
  have v := mul_le_mul_of_nonneg_left t (show 0 ≤ 1-x by linarith)
  have u := mul_le_mul_of_nonneg_left l p.le
  have g := mul_le_mul_of_nonneg_left k (mul_pos p h.pos).le
  linarith only [u,v,g,congrArg (fun y : ℝ => (z-7*w)*y) e]

#print axioms Tilt.quadratic_control
#print axioms Tilt.deficit
end Bounds564.Profile
