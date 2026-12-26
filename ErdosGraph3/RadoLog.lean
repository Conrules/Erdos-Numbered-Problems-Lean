import ErdosGraph3.RadoPoint
import Mathlib.Tactic.FieldSimp

/-!
# An explicit logarithmic estimate

We take activity 1/log n and tangent point n/(log n)^2.
All logarithms are natural. The parameter s can be any number at
least 3 with s >= 2 + log s. A rational choice 3.146193221 is
certified in RadoParameter.
-/

noncomputable section
namespace Bounds112
open HardCore Real
namespace HardCore

def factor (x : ℝ) := 1 + log x - 2*log (log x)
def rhs (s x : ℝ) := s + (1+2*s)/log x

theorem param_ok {x : ℝ} (hx : 0 < x) (h : 0 < log x) :
    1 ≤ x/(log x)^2 ∧ 1 + log (x/(log x)^2) = factor x := by
  have a := log_le_sub_one_of_pos (show 0 < log x / 2 by positivity)
  rw [log_div h.ne' (by norm_num)] at a
  have b := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have c : log (x/(log x)^2) = log x - 2*log (log x) := by
    rw [log_div hx.ne' (by positivity),log_pow]
    norm_num
  constructor
  · apply (log_nonneg_iff (by positivity)).mp
    linarith only [a,b,c]
  · rw [c,factor]
    ring

theorem factor_pos {x : ℝ} (hx : 0 < x) (h : 0 < log x) :
    0 < factor x := by
  obtain ⟨a,e⟩ := param_ok hx h
  rw [← e]
  exact add_pos_of_pos_of_nonneg one_pos (log_nonneg a)

theorem parameter_simplify {x s : ℝ} (hx : 1 ≤ x) (h : 0 < log x) (hs : 0 < s) :
    (x-1)*((x/(log x)^2)/(1/log x) + s*(1+2*(1/log x))*(x-1)) ≤
      x^2 * rhs s x := by
  have hxp : 0 < x := by linarith
  calc
    _ ≤ x*((x/(log x)^2)/(1/log x) + s*(1+2*(1/log x))*x) := by
      have p : 0 ≤ x-1 := by linarith
      exact mul_le_mul (by linarith) (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity) hxp.le
    _ = _ := by
      unfold rhs
      field_simp
      ring

end HardCore

theorem erdos112_logarithmic {n : ℕ} {s : ℝ}
    (h : 1 ≤ log (n : ℝ)) (hs : 3 ≤ s) (ls : 2+log s ≤ s) :
    factor n * ((directed n 3 : ℝ)-n) ≤ (n : ℝ)^2 * rhs s n := by
  have hn : 1 ≤ n := by
    by_contra! z
    have : n = 0 := by omega
    norm_num [this] at h
  have hp : 0 < log (n : ℝ) := by linarith
  have nx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a,e⟩ := param_ok (by linarith : (0 : ℝ) < n) hp
  have t := erdos112_activity hn (show 0 < 1/log (n : ℝ) by positivity)
    (one_div_le_one_div_of_le one_pos h |>.trans (by simp)) hs ls a
  rw [e] at t
  exact t.trans (parameter_simplify nx hp (by linarith))

theorem erdos112_log {n : ℕ} (h : 1 ≤ log (n : ℝ)) :
    (1 + log (n : ℝ) - 2*log (log n)) * ((directed n 3 : ℝ)-n) ≤
      (n : ℝ)^2 * (3.146193221 + 7.292386442/log n) := by
  have r := erdos112_logarithmic h (show 3 ≤ coeff by norm_num [coeff]) coeff_log
  unfold factor rhs coeff at r
  linarith only [r]

#print axioms erdos112_logarithmic
#print axioms erdos112_log
end Bounds112
