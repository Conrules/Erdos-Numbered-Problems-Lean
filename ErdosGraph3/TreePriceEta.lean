import ErdosGraph3.TreeTripleOrdered
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# The cost of the larger part of a split

For a proportion x at most one half, eta measures how the
complementary part reacts to a small change in the exponent.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

def eta (x : ℝ) := -(1-x)*log (1-x)/x

lemma small_log (p : 0 < x) (q : x ≤ 1/2) : log x ≤ -(1/2) :=
  (log_le_sub_one_of_pos p).trans (by linarith)

lemma half_log : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have a := small_log (by norm_num : (0:ℝ) < 1/2) le_rfl
  rw [one_div,log_inv] at a
  exact ⟨by linarith only [a],by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]⟩

lemma complement_log (p : 0 < x) (q : x ≤ 1/2) :
    -1 ≤ log (1-x) ∧ log (1-x) ≤ -x := by
  have t := log_le_log (by norm_num : (0:ℝ) < 1/2) (show 1/2 ≤ 1-x by linarith)
  rw [one_div,log_inv] at t
  constructor
  · linarith only [t,half_log.2]
  exact (log_le_sub_one_of_pos (by linarith : 0 < 1-x)).trans (by linarith)

lemma tangent (h : 0 < x) : -(x*log x) ≤ 1-x := by
  have s := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at s
  have u := mul_le_mul_of_nonneg_left s h.le
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at u
  linarith only [u]

lemma eta_range (p : 0 < x) (q : x ≤ 1/2) : 0 ≤ eta x ∧ eta x ≤ 1 := by
  have c : 0 < 1-x := by linarith
  rw [eta]
  constructor
  · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (by linarith [(complement_log p q).2])) p.le
  rw [div_le_iff₀ p]
  linarith only [tangent c]

#print axioms half_log
#print axioms tangent
#print axioms eta_range
end Bounds564.Profile
