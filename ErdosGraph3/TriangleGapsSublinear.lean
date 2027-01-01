import ErdosGraph3.TriangleGapsDensity

/-!
# Erdős 544(ii) on one set of natural density one

Remove a single explicit exceptional set. On what remains,
the gap divided by k tends to zero, with a square root of a
logarithm saving. No assertion is made about every index.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical
open Asymptotics
open scoped Filter

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

def regular : Set ℕ := {k | cost k ≤ √(L k)}

theorem negligible : DensityZero regularᶜ := by
  apply exceptional
  intro t
  filter_upwards [(tendsto_sqrt_atTop.comp L_grows).eventually_ge_atTop t] with k p q
  change ¬cost k ≤ √(L k) at q
  exact p.trans (not_le.mp q).le

theorem estimate (p : 2 ≤ k) (i : k ∈ regular) : gap k * √(L k) ≤ k := by
  have q : 0 < k := by omega
  have b := L_pos p
  have w := (div_le_iff₀ (show (0:ℝ) < k by positivity)).mp
    (show gap k * L k / k ≤ √(L k) from i)
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr b)
  rw [mul_assoc,← sq,sq_sqrt b.le, mul_comm (k:ℝ)]
  exact w

theorem erdos_544_ii_density :
    ∃ S : Set ℕ, DensityZero Sᶜ ∧
      (fun k : ℕ => (R 3 (k+1):ℝ) - R 3 k) =o[atTop ⊓ 𝓟 S] (fun k : ℕ => (k:ℝ)) := by
  refine ⟨regular,negligible,?_⟩
  rw [isLittleO_iff]
  intro ε e
  rw [eventually_inf_principal]
  filter_upwards [(tendsto_sqrt_atTop.comp L_grows).eventually_ge_atTop (1/ε),
    eventually_ge_atTop 2] with k w p i
  have a := gap_nonneg (by omega : 1 ≤ k)
  change ‖gap k‖ ≤ ε*‖(k:ℝ)‖
  rw [Real.norm_of_nonneg a,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have b := (div_le_iff₀ e).mp (show 1/ε ≤ √(L k) from w)
  calc
    _ ≤ gap k * (√(L k) * ε) := le_mul_of_one_le_right a b
    _ ≤ _ := by
      rw [← mul_assoc,mul_comm ε]
      exact mul_le_mul_of_nonneg_right (estimate p i) e.le

#print axioms negligible
#print axioms estimate
#print axioms erdos_544_ii_density
end Bounds544
