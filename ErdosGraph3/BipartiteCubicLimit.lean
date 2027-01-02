import ErdosGraph3.BipartiteCubicFit
import ErdosGraph3.BipartiteCubicUpper

/-!
# Erdős 558 for two parts of size three

The classical leading term, in the least forcing order convention.
See Alon, Rónyai and Szabó, Theorem 3,
https://www.tau.ac.il/~nogaa/PDFS/norm7.pdf .
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

open Moment (R forced ceiling)

theorem lower (h : c < 1) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^3 < R k 3 3 := by
  filter_upwards [arrays h,eventually_ge_atTop 1] with k l p
  obtain ⟨n,i,j⟩ := l
  exact j.trans (by exact_mod_cast i.lower p)

theorem erdos558_three :
    Tendsto (fun k : ℕ => (R k 3 3:ℝ)/(k:ℝ)^3) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro c w
    filter_upwards [lower w,eventually_gt_atTop 0] with k f j
    exact (lt_div_iff₀ (by positivity)).mpr f
  intro c w
  have y : Tendsto (fun k : ℕ => (c-1)*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr w)
  filter_upwards [y.eventually_gt_atTop 3,eventually_ge_atTop 12] with k g p
  change 3 < (c-1)*k at g
  have d : (R k 3 3:ℝ)+2*k ≤ (k:ℝ)^3+3*k^2+13 := by exact_mod_cast upper p
  have z : (12:ℝ) ≤ k := by exact_mod_cast p
  have e : (0:ℝ) < k := by linarith only [z]
  rw [div_lt_iff₀ (by positivity)]
  linarith only [d,z,mul_lt_mul_of_pos_right g (sq_pos_of_pos e)]

#print axioms lower
#print axioms erdos558_three
end Bounds558.Cubic
