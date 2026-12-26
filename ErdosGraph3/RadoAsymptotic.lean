import ErdosGraph3.RadoLog

/-!
# A constant for the n^2/log n estimate in problem 112

The order of growth in this slice is classical. See
Ihringer, Rajendraprasad and Weinert (arXiv:1707.09556).
Here for each C > 3.146193221 the bound C n^2 / log n holds
eventually. More generally one may take C greater than the
larger positive solution of s = 2 + log s.
-/

noncomputable section
namespace Bounds112
open Filter Real HardCore
open scoped Topology

namespace HardCore

def scaled (x : ℝ) := 1 + 1/log x - 2*(log (log x)/log x)
def majorant (s x : ℝ) := log x / x + rhs s x / scaled x

theorem scaled_atTop : Tendsto scaled atTop (𝓝 1) := by
  have i : Tendsto (fun x : ℝ => 1/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have j : Tendsto (fun x : ℝ => log (log x)/log x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  simpa only [add_zero,mul_zero,sub_zero] using!
    (tendsto_const_nhds (x := (1 : ℝ))).add i |>.sub (j.const_mul 2)

theorem majorant_atTop (s : ℝ) : Tendsto (majorant s) atTop (𝓝 s) := by
  have l : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have r : Tendsto (rhs s) atTop (𝓝 s) := by
    have i : Tendsto (fun x : ℝ => (1+2*s)/log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_atTop
    simpa only [add_zero] using! (tendsto_const_nhds (x := s)).add i
  simpa only [div_one,zero_add] using! l.add (r.div scaled_atTop one_ne_zero)

theorem normalize {x s z : ℝ} (hx : 0 < x) (hp : 0 < log x)
    (b : factor x * (z-x) ≤ x^2 * rhs s x) :
    z*log x ≤ majorant s x * x^2 := by
  have hf := factor_pos hx hp
  have e : scaled x = factor x / log x := by
    unfold scaled factor
    field_simp
    ring
  have t : z-x ≤ x^2 * rhs s x / factor x :=
    (le_div_iff₀ hf).mpr (by linarith only [b])
  have g : majorant s x * x^2 = x * log x + (x^2 * rhs s x / factor x) * log x := by
    rw [majorant,e]
    field_simp
  rw [g]
  linarith only [mul_le_mul_of_nonneg_right t hp.le]

end HardCore

theorem erdos112_eventually {s C : ℝ} (hs : 3 ≤ s) (ls : 2+log s ≤ s) (gt : s < C) :
    ∀ᶠ n : ℕ in atTop, (directed n 3 : ℝ)*log n ≤ C*(n : ℝ)^2 := by
  have seq : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a := ((majorant_atTop s).comp seq).eventually (gt_mem_nhds gt)
  have b := (tendsto_log_atTop.comp seq).eventually (eventually_ge_atTop 1)
  filter_upwards [a,b,seq.eventually (eventually_gt_atTop 0)] with n m hn np
  change majorant s (n : ℝ) < C at m
  change 1 ≤ log (n : ℝ) at hn
  change (0 : ℝ) < n at np
  exact (normalize np (by linarith only [hn]) (erdos112_logarithmic hn hs ls)).trans
    (mul_le_mul_of_nonneg_right m.le (sq_nonneg _))

theorem erdos112_asymptotic {C : ℝ} (h : 3.146193221 < C) :
    ∀ᶠ n : ℕ in atTop, (directed n 3 : ℝ)*log n ≤ C*(n : ℝ)^2 :=
  erdos112_eventually (show 3 ≤ coeff by norm_num [coeff]) coeff_log h

#print axioms erdos112_eventually
#print axioms erdos112_asymptotic
end Bounds112
