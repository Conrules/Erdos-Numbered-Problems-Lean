import ErdosGraph3.RadoGrowth

/-!
# One asymptotic constant works for all transitive sizes at once

For each C > 3.146193221, eventually in n and simultaneously for
every j >= 0, the threshold k(n,j+2) is at most n (Cn/log n)^j.
In particular j need not be fixed as n grows.

The order of the upper bound for fixed j is classical
(Ihringer, Rajendraprasad and Weinert, arXiv:1707.09556,
Theorems 1.2 and 1.3). Their proof also gives exponential dependence
on tournament size. Here the small explicit base comes from an
activity scaled to the internal degrees of the two sides of a
neighbourhood.
-/

noncomputable section
namespace Bounds112
open Filter Real HardCore
open scoped Topology

namespace Uniform

theorem den_atTop : Tendsto (fun x : ℝ => den x/log x) atTop (𝓝 1) := by
  have i : Tendsto (fun x : ℝ => (1+log 2)/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have j : Tendsto (fun x : ℝ => log (log x)/log x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have v : Tendsto (fun x : ℝ => (1+log 2)/log x + 1 - 3*(log (log x)/log x))
      atTop (𝓝 1) := by
    simpa only [zero_add,mul_zero,sub_zero] using!
      (i.add (tendsto_const_nhds (x := (1 : ℝ)))).sub (j.const_mul 3)
  apply v.congr'
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with x hx
  unfold den
  field_simp

theorem num_atTop (s : ℝ) : Tendsto (num s) atTop (𝓝 s) := by
  have i : Tendsto (fun x : ℝ => (6+2*s)/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  simpa only [add_zero] using! (tendsto_const_nhds (x := s)).add i

theorem growth_atTop (s : ℝ) :
    Tendsto (fun x : ℝ => growth s x * log x / x) atTop (𝓝 s) := by
  have a : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have e := a.add ((num_atTop s).div den_atTop one_ne_zero)
  rw [div_one,zero_add] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx hl
  have p : 0 < log x := by linarith
  have d : 0 < den x := by linarith only [(den_bounds hl).1]
  change log x / x + num s x / (den x / log x) = growth s x * log x / x
  unfold growth
  field_simp

end Uniform

theorem erdos112_uniform_of_log {s C : ℝ}
    (hs : 3 ≤ s) (ls : 2+log s ≤ s) (gt : s < C) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      (directed n (j+2) : ℝ) ≤ n * (C*n/log n)^j := by
  have seq : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a := ((Uniform.growth_atTop s).comp seq).eventually (gt_mem_nhds gt)
  have b := (tendsto_log_atTop.comp seq).eventually (eventually_ge_atTop 1)
  filter_upwards [a,b,seq.eventually (eventually_gt_atTop 0)] with n m hn np
  change Uniform.growth s n * log n / n < C at m
  change 1 ≤ log (n : ℝ) at hn
  change (0 : ℝ) < n at np
  have p := (Uniform.growth_large np hn hs).1
  have r : Uniform.growth s n ≤ C*n/log n :=
    (le_div_iff₀ (by linarith : 0 < log (n : ℝ))).mpr ((div_lt_iff₀ np).mp m).le
  intro j
  exact (erdos112_all_sizes hn hs ls j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) r _) np.le)

theorem erdos112_uniform {C : ℝ} (h : 3.146193221 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      (directed n (j+2) : ℝ) ≤ n * (C*n/log n)^j :=
  erdos112_uniform_of_log (show 3 ≤ coeff by norm_num [coeff]) coeff_log h

#print axioms erdos112_uniform_of_log
#print axioms erdos112_uniform
end Bounds112
