import ErdosGraph3.TriangleWindowsBase

/-!
# The benchmark beats every smaller power

Use the repository's finite off-diagonal lower bound for
R(3,d). The threshold in every interval of length d grows
faster than a fixed constant times d^x for each 0 ≤ x < 1.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

theorem benchmark_power (a : 0 ≤ x) (b : x < 1) (u : 0 < c) :
    ∀ᶠ d : ℕ in atTop, c*(d:ℝ)^x < benchmark d := by
  have f : x+1 < Blocks.power 2 := by unfold Blocks.power;norm_num;linarith
  filter_upwards [eventually_ge_atTop 2,
    Blocks.power_grows 2 f (show 1 ≤ c+1 by linarith),
    Blocks.base_grows 2 (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 2)]
    with d p r w
  rw [rpow_zero,mul_one] at w
  have l := r.trans_lt (Blocks.estimate p (by decide : 2 ≤ 2) w)
  have m := gap_nonneg (by omega : 1 ≤ d)
  unfold gap at m
  have v : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have g : 0 < d := by omega
  have z := one_le_rpow v a
  rw [rpow_add_one (by positivity)] at l
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [m,l,one_le_mul_of_one_le_of_one_le z v]

theorem unbounded : Tendsto benchmark atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [benchmark_power le_rfl (by norm_num) (show 0 < |t|+1 by positivity)]
    with d p
  rw [rpow_zero,mul_one] at p
  linarith only [p,le_abs_self t]

#print axioms benchmark_power
#print axioms unbounded
end Bounds544
