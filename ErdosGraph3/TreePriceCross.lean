import ErdosGraph3.TreePriceComplement

/-!
# Crossed splits cannot both exceed the parent

The two small fractions can be different. If both branches were
too large, the second inequality would force the small fractions
to be close on the logarithmic scale. The variation estimate for
eta then contradicts the sum of the two inequalities.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

def gain (z w x : ℝ) := x*exp ((z+30*w)*log x)

def charge (z w x : ℝ) := x*exp (z*eta x-12*w)

lemma crossed_logs (h : Tilt z w) (hz : 0 ≤ z)
    (a : 0 < x) (b : x ≤ 1/2) (p : 0 < u) (q : u ≤ 1/2)
    (i : log u + (-z*eta u-12*w) < log x + (z+30*w)*log x)
    (j : log x + (z*eta x-12*w) < log u + (-z+30*w)*log u) : False := by
  have l := small_log a b
  have r := small_log p q
  have v := mul_le_mul_of_nonneg_left l h.pos.le
  have t := mul_le_mul_of_nonneg_left r h.pos.le
  have y : log x-log u ≤ -z*log u + 12*w := by
    linarith only [j,t,h.pos,mul_nonneg hz (eta_range a b).1]
  have d : eta u-eta x ≤ -z*log u + 12*w := by
    refine (eta_modulus a b p q).trans (max_le ?_ y)
    exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hz)
      (by linarith)) (by linarith only [h.pos])
  have s := mul_le_mul_of_nonpos_right h.quadratic (show log u ≤ 0 by linarith)
  have f := mul_le_mul_of_nonneg_right (abs_le.mp h.size).2 h.pos.le
  linarith only [i,j,v,t,h.pos,s,f,mul_le_mul_of_nonneg_left d hz,
    mul_le_mul_of_nonneg_left y hz]

lemma cross_positive (h : Tilt z w) (hz : 0 ≤ z)
    (a : 0 < x) (b : x ≤ 1/2) (p : 0 < u) (q : u ≤ 1/2) :
    gain z w x ≤ charge (-z) w u ∨ gain (-z) w u ≤ charge z w x := by
  by_contra! v
  obtain ⟨v,t⟩ := v
  unfold gain charge at v t
  have i := log_lt_log (by positivity) v
  have j := log_lt_log (by positivity) t
  rw [log_mul p.ne' (by positivity),log_exp,log_mul a.ne' (by positivity),log_exp] at i
  rw [log_mul a.ne' (by positivity),log_exp,log_mul p.ne' (by positivity),log_exp] at j
  exact crossed_logs h hz a b p q i j

theorem cross (h : Tilt z w) (a : 0 < x) (b : x ≤ 1/2) (p : 0 < u) (q : u ≤ 1/2) :
    gain z w x ≤ charge (-z) w u ∨ gain (-z) w u ≤ charge z w x := by
  rcases le_total 0 z with s|s
  · exact cross_positive h s a b p q
  simpa only [neg_neg,or_comm] using cross_positive h.flip (neg_nonneg.mpr s) p q a b

#print axioms crossed_logs
#print axioms cross
end Bounds564.Profile
