import ErdosGraph3.CubeCriticalThreshold
import ErdosGraph3.CubeSweepLimit

/-!
# The last zero is the limiting square-free density

The zero set of the square profile is a closed interval
inside [0,1]. Its right endpoint is the infimum and the limit
of the finite square-free densities. This identifies the
unknown constant without prescribing its value.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Critical

open Bounds86.Dense Bounds86.Shape

variable {m n : ℕ} {f : Rules (Fin n)} {g : Rules (Fin m)} {p q s : ℝ}

open Bounds86.Rate SimpleGraph
variable {i j : Fin n} {x : Finset (Fin n)} {H : Graph n}

open Filter Topology

theorem at_half : profile (1/2) = 0 := by
  have hp : (1:ℝ)/2 ≤ 1 := by norm_num
  apply le_antisymm _ (profile_nn hp)
  by_contra! h
  let η := profile (1/2)/3
  have e : 0 < η := div_pos h (by norm_num)
  obtain ⟨n,hn,a,b⟩ := ((eventually_ge_atTop 2).and
    ((Shape.limit hp e).and (erdos_86_ordered_limit η e))).exists
  obtain ⟨H,u,_,v,w⟩ := (b 0 le_rfl (by norm_num)).2
  rw [add_zero] at v
  have t := (mul_le_mul_iff_left₀ (square_pos hn)).mp ((a.1 H u v).trans w)
  dsimp [η] at t
  linarith only [t,h]

def boundary := sInf (Set.range fun m : ℕ => extreme (m+1))

theorem le_boundary (h : ∀ n : ℕ, 0 < n → p ≤ extreme n) : p ≤ boundary := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨n,rfl⟩
  exact h _ (Nat.succ_pos n)

theorem half_le : 1/2 ≤ boundary :=
  le_boundary ((zero_iff (by norm_num : (1:ℝ)/2 ≤ 1)).mp at_half)

theorem boundary_le (hn : 0 < n) : boundary ≤ extreme n := by
  have t := (zero_iff (by norm_num : (1:ℝ)/2 ≤ 1)).mp at_half
  have b : BddBelow (Set.range fun m : ℕ => extreme (m+1)) := by
    refine ⟨1/2,?_⟩
    rintro _ ⟨m,rfl⟩
    exact t _ (Nat.succ_pos m)
  exact csInf_le b ⟨n-1,by simp only [Nat.sub_add_cancel hn]⟩

theorem boundary_unit : boundary ≤ 1 := (boundary_le (Nat.succ_pos 0)).trans (extreme_le 1)

theorem last_zero (hp : p ≤ 1) : profile p = 0 ↔ p ≤ boundary :=
  (zero_iff hp).trans ⟨le_boundary,fun v _ hn => v.trans (boundary_le hn)⟩

theorem positive (hp : p ≤ 1) : 0 < profile p ↔ boundary < p := by
  constructor
  · intro h
    exact lt_of_not_ge fun u => h.ne' ((last_zero hp).mpr u)
  intro h
  exact lt_of_le_of_ne (profile_nn hp) fun u => h.not_ge ((last_zero hp).mp u.symm)

theorem convergence : Tendsto extreme atTop (𝓝 boundary) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact ha.trans_le (boundary_le hn)
  rcases le_or_gt b 1 with v|v
  · filter_upwards [eventually_ge_atTop 1,positive_eventually v ((positive v).mpr hb)] with n hn h
    exact (forces_iff hn).mp h
  exact Eventually.of_forall fun n => (extreme_le n).trans_lt v

end Critical

#print axioms Critical.at_half
#print axioms Critical.last_zero
#print axioms Critical.positive
#print axioms Critical.convergence
end Bounds86
