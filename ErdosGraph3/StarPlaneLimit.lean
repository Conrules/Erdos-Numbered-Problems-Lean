import ErdosGraph3.StarPlaneError
import ErdosGraph3.PrimeWindowIntervals

/-!
# The square-root term for every sufficiently large star

The two-term asymptotic in Erdős 552(i) follows from fixed-ratio
prime intervals. No quantitative prime-gap hypothesis is needed.
Stronger error bounds are known in the literature, see Chen et al.,
Star-quadrilateral Ramsey Number and Beyond, Section 2, Theorem 2.7.
We leave exact values in general and part (ii) open.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

open Real Filter
open scoped Topology
variable {n N q m k d r : ℕ} {x y c ε : ℝ}

lemma nearest (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, IsPrimePow q ∧ √(n:ℝ) < q ∧
      (q:ℝ) < (1+ε)*√(n:ℝ) := by
  filter_upwards [Bounds766.PrimeWindow.three_mod_four
    (show (0:ℝ) < 1 by norm_num) (show 1 < 1+ε by linarith)] with n i
  obtain ⟨q,h,_,a,b⟩ := i
  rw [one_mul] at a
  exact ⟨q,(isPrimePow_nat_iff q).mpr ⟨q,1,h,by decide,pow_one q⟩,a,b⟩

theorem eventual_lower (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)+(1-ε)*√(n:ℝ) < ramsey n := by
  filter_upwards [nearest u] with n v
  obtain ⟨q,h,i,j⟩ := v
  linarith only [j,prime_error h i.le]

theorem eventual_upper (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (ramsey n:ℝ) < n + (1+ε)*√(n:ℝ) := by
  have v : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [v.eventually (eventually_gt_atTop (2/ε)),eventually_ge_atTop 2] with n i j
  have t := (div_lt_iff₀ u).mp i
  linarith only [t,upper_real j]

theorem erdos552_asymptotic :
    Tendsto (fun n : ℕ => ((ramsey n:ℝ)-n)/√(n:ℝ)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε u
  filter_upwards [eventual_lower u,eventual_upper u,eventually_gt_atTop 0] with n a b i
  have r : 0 < √(n:ℝ) := by positivity
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ r]
    linarith only [a]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ r]
  linarith only [b]
#print axioms nearest
#print axioms eventual_lower
#print axioms eventual_upper
#print axioms erdos552_asymptotic
end Bounds552.Plane
