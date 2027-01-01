import ErdosGraph3.TriangleGapsSublinear

/-!
# Approaching the average scale on a density-one set

For every real sequence g tending to infinity, choose one
set of natural density one on which the gaps are little-oh
of k g(k) / (log(k+2) − 1). The set may depend on g.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical
open Asymptotics
open scoped Filter

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

theorem erdos_544_ii_rate {g : ℕ → ℝ} (h : Tendsto g atTop atTop) :
    ∃ S : Set ℕ, DensityZero Sᶜ ∧
      gap =o[atTop ⊓ 𝓟 S] (fun k => k * g k / L k) := by
  let S := {k | cost k ≤ √(g k)}
  have z := tendsto_sqrt_atTop.comp h
  refine ⟨S,exceptional ?_,?_⟩
  · intro a
    filter_upwards [z.eventually_ge_atTop a] with k p q
    change ¬cost k ≤ √(g k) at q
    exact p.trans (not_le.mp q).le
  rw [isLittleO_iff]
  intro ε e
  rw [eventually_inf_principal]
  filter_upwards [z.eventually_ge_atTop (1/ε),h.eventually_ge_atTop 0,
    eventually_ge_atTop 2] with k w u p i
  have l := L_pos p
  have t : 0 < k := by omega
  have a : cost k ≤ ε*g k := calc
    _ ≤ √(g k) := i
    _ ≤ √(g k) * (√(g k)*ε) := le_mul_of_one_le_right (sqrt_nonneg _)
      ((div_le_iff₀ e).mp (show 1/ε ≤ √(g k) from w))
    _ = _ := by rw [← mul_assoc,← sq,sq_sqrt u,mul_comm]
  have b := (div_le_iff₀ (show (0:ℝ) < k by positivity)).mp a
  rw [Real.norm_of_nonneg (gap_nonneg (by omega : 1 ≤ k)),Real.norm_of_nonneg
    (show 0 ≤ k*g k/L k by positivity),← mul_div_assoc,le_div_iff₀ l]
  linarith only [b]

#print axioms erdos_544_ii_rate
end Bounds544
