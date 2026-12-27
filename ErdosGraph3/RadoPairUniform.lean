import ErdosGraph3.RadoBudget
import ErdosGraph3.RadoAll

/-!
# A smaller exponential base for problem 112

For every C > 3.059436819, eventually for all n and simultaneously
for every j, k(n,j+2) ≤ n (Cn/log n)^j. The new ingredient in
the coefficient is the comparison on two independent draws with
an intersection term. The logarithmic order for fixed j is known.
See https://www.erdosproblems.com/112 and arXiv:1707.09556.
-/

noncomputable section
namespace Bounds112
open Filter Real HardCore
open scoped Topology

namespace Uniform

theorem priced_feasible {x c e : ℝ} (hx : 0 < x) (hl : 1 ≤ log x)
    (hc : 3 ≤ c) (he : 0 ≤ e) (hs : e ≤ 2*c) (price : Price c e) :
    PricedTest x (growth c x) (log x) (2*x/(log x)^3) c e := by
  have p : 0 < log x := by linarith
  obtain ⟨b,z⟩ := growth_large hx hl hc
  have lb := (den_bounds hl).1
  have d : 0 < den x := by linarith
  refine ⟨b,p,?_,by linarith,he,price,?_⟩
  · apply (log_nonneg_iff (by positivity)).mp
    rw [den_eq hx hl] at lb
    linarith only [lb]
  have g : 1+2*x/growth c x ≤ 3*log x := by
    have v : 2*x/growth c x ≤ 2*log x := (div_le_iff₀ (by linarith : 0 < growth c x)).mpr
      (by linarith only [z])
    linarith only [v,hl]
  rw [← den_eq hx hl]
  calc
    _ ≤ 2*x/(log x)^3 * log x * (3*log x) + c*(1+2/log x)*x :=
      add_le_add (mul_le_mul_of_nonneg_left g (by positivity))
        (mul_le_mul_of_nonneg_right (by
          have v := div_le_div_of_nonneg_right hs p.le
          rw [mul_add,mul_one,← mul_div_assoc,mul_comm c 2]
          exact add_le_add le_rfl v) hx.le)
    _ = den x * (growth c x - 1) := by
      unfold growth num
      field_simp
      ring

end Uniform

theorem erdos112_priced_all {n : ℕ} {c e : ℝ}
    (hl : 1 ≤ log (n : ℝ)) (hc : 3 ≤ c) (he : 0 ≤ e) (es : e ≤ 2*c)
    (price : Price c e) (j : ℕ) :
    (directed n (j+2) : ℝ) ≤ n * Uniform.growth c n ^ j := by
  have hn : 1 ≤ n := by
    by_contra! z
    have : n = 0 := by omega
    norm_num [this] at hl
  exact erdos112_budget hn (Uniform.priced_feasible (by positivity) hl hc he es price) j

theorem erdos112_priced_uniform {s e C : ℝ}
    (hs : 3 ≤ s) (he : 0 ≤ e) (es : e ≤ 2*s) (price : Price s e) (gt : s < C) :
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
  exact (erdos112_priced_all hn hs he es price j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) r _) np.le)

theorem erdos112_pair_all {n : ℕ} (hl : 1 ≤ log (n : ℝ)) (j : ℕ) :
    (directed n (j+2) : ℝ) ≤ n * Uniform.growth 3.059436819 n ^ j :=
  erdos112_priced_all hl (by norm_num) (by norm_num) (by norm_num) pair_numeric j

theorem erdos112_pair_uniform {C : ℝ} (h : 3.059436819 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      (directed n (j+2) : ℝ) ≤ n * (C*n/log n)^j :=
  erdos112_priced_uniform (by norm_num) (by norm_num) (by norm_num) pair_numeric h

theorem erdos112_pair_triangle {C : ℝ} (h : 3.059436819 < C) :
    ∀ᶠ n : ℕ in atTop, (directed n 3 : ℝ) ≤ C*n^2/log n := by
  filter_upwards [erdos112_pair_uniform h] with n hn
  have i := hn 1
  rw [pow_one] at i
  exact i.trans_eq (by ring)

#print axioms erdos112_pair_all
#print axioms erdos112_pair_uniform
#print axioms erdos112_pair_triangle
end Bounds112
