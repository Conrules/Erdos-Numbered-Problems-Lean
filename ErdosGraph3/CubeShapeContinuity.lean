import ErdosGraph3.CubeShapeConvex
import ErdosGraph3.CubeShapeLines
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The optimal Lipschitz constant of the profile

The tangent of slope four at p = 1 is a lower support line.
Convexity bounds every earlier secant slope by four. The
constant cannot be lowered, by the exact high-density formula.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

open Bounds86.Dense

variable {p q a b : ℝ}

theorem fourth (hq : q ≤ 1) : 4*q-3 ≤ profile q := by
  linarith only [degree_line (s := 1) (by norm_num) hq]

theorem difference (h : p ≤ q) (hq : q ≤ 1) :
    profile q - profile p ≤ 4*(q-p) := by
  rcases h.eq_or_lt with rfl|l
  · simp
  rcases hq.eq_or_lt with rfl|u
  · linarith only [fourth l.le,profile_unit (show (1:ℝ) ≤ 1 from le_rfl)]
  have t := convex.slope_mono_adjacent (show p ∈ Set.Iic (1:ℝ) from l.le.trans u.le)
    (show (1:ℝ) ∈ Set.Iic (1:ℝ) from Set.mem_Iic.mpr le_rfl) l u
  have w : (profile 1 - profile q)/(1-q) ≤ 4 := by
    apply (div_le_iff₀ (sub_pos.mpr u)).mpr
    linarith only [fourth u.le,profile_unit (show (1:ℝ) ≤ 1 from le_rfl)]
  exact (div_le_iff₀ (sub_pos.mpr l)).mp (t.trans w)

theorem lipschitz : LipschitzOnWith 4 profile (Set.Iic 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rw [Real.dist_eq,Real.dist_eq]
  norm_num only [NNReal.coe_ofNat]
  rcases le_total p q with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (profile_mono h hq)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [difference h hq]
  rw [abs_of_nonneg (sub_nonneg.mpr (profile_mono h hp)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact difference h hp

theorem optimal {c : ℝ} (hc : c < 4) :
    ∃ t : ℝ, 3/4 ≤ t ∧ t < 1 ∧ c*(1-t) < profile 1 - profile t := by
  obtain ⟨t,ht,u⟩ := exists_between (max_lt (by norm_num : (3:ℝ)/4 < 1)
    (by linarith only [hc] : (c-1)/3 < 1))
  obtain ⟨r,s⟩ := max_lt_iff.mp ht
  refine ⟨t,r.le,u,?_⟩
  rw [high (by norm_num) le_rfl,high r.le u.le,curve,curve]
  linarith only [mul_pos (sub_pos.mpr u) (sub_pos.mpr s)]

end Shape

#print axioms Shape.difference
#print axioms Shape.lipschitz
#print axioms Shape.optimal
end Bounds86
