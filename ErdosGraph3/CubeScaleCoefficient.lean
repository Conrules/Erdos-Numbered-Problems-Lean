import ErdosGraph3.CubeScaleProfile

/-!
# A right-hand quadratic coefficient at one half

The quotient F(p)/(p−1/2)² is monotone, so it has a
right-hand limit at one half. If positive, this coefficient
would give the conjecture with an inverse square-root error.
Its positivity is not assumed in the existence theorem.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Scale

open Bounds86.Shape Bounds86.Dense Bounds86.Sweep

variable {m n d k : ℕ} {f : Rules (Fin m)} {D : Plan m n d} {i j : Fin n}
  {p q t : ℝ}

open Filter Topology

def quotient (p : ℝ) := profile p / (p-1/2)^2

def values := quotient '' Set.Ioc (1/2) 1

def coefficient := sInf values

theorem sample : (3:ℝ) ∈ values := by
  refine ⟨3/4,⟨by norm_num,by norm_num⟩,?_⟩
  rw [quotient,contact]
  norm_num

theorem monotone : MonotoneOn quotient (Set.Ioc (1/2) 1) := by
  intro p hp q hq e
  exact (div_le_div_iff₀ (pow_pos (sub_pos.mpr hp.1) 2)
    (pow_pos (sub_pos.mpr hq.1) 2)).mpr (Scale.compare hp.1.le e hq.2)

theorem values_nn (v : q ∈ values) : 0 ≤ q := by
  obtain ⟨p,h,rfl⟩ := v
  exact div_nonneg (profile_nn h.2) (sq_nonneg _)

theorem coeff_nn : 0 ≤ coefficient := le_csInf ⟨_,sample⟩ fun _ e => values_nn e

theorem coeff_le (h : p ∈ Set.Ioc (1/2:ℝ) 1) : coefficient ≤ quotient p :=
  csInf_le (show BddBelow values from ⟨0,fun _ u => values_nn u⟩) ⟨p,h,rfl⟩

theorem quadratic_limit : Tendsto quotient (𝓝[>] (1/2:ℝ)) (𝓝 coefficient) := by
  refine tendsto_order.mpr ⟨fun s hs => ?_,fun s hs => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (1/2:ℝ) < 1 by norm_num)] with x hx
    exact hs.trans_le (coeff_le ⟨hx.1,hx.2.le⟩)
  obtain ⟨_,⟨p,h,rfl⟩,u⟩ := exists_lt_of_csInf_lt (show values.Nonempty from ⟨_,sample⟩) hs
  filter_upwards [Ioo_mem_nhdsGT h.1] with x hx
  exact (monotone ⟨hx.1,hx.2.le.trans h.2⟩ h hx.2.le).trans_lt u

theorem floor (hp : 1/2 ≤ p) (fp : p ≤ 1) :
    coefficient * (p-1/2)^2 ≤ profile p := by
  rcases hp.eq_or_lt with rfl|h
  · rw [Critical.at_half,sub_self]; norm_num
  exact (le_div_iff₀ (pow_pos (sub_pos.mpr h) 2)).mp (coeff_le ⟨h,fp⟩)

theorem finite_cap (hn : 0 < n) :
    coefficient * (Critical.extreme n-1/2)^2 * n ≤ Critical.extreme n := by
  have u := floor (Critical.half_le.trans (Critical.boundary_le hn)) (Critical.extreme_le n)
  exact (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)).trans (Critical.upper hn)

theorem sufficient (h : 0 < coefficient) : Critical.boundary = 1/2 := by
  refine le_antisymm ?_ Critical.half_le
  by_contra! t
  have w := (mul_pos h (pow_pos (sub_pos.mpr t) 2)).trans_le (floor t.le Critical.boundary_unit)
  exact w.ne' ((Critical.last_zero Critical.boundary_unit).mpr le_rfl)

end Scale

#print axioms Scale.monotone
#print axioms Scale.quadratic_limit
#print axioms Scale.floor
#print axioms Scale.finite_cap
#print axioms Scale.sufficient
end Bounds86
