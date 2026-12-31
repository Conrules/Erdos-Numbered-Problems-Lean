import ErdosGraph3.SkewRampLimit

/-!
# The leading lower coefficient near one half

First let the order of the graph grow at fixed α, then let α approach
one half from below. All logarithms are natural.
-/

noncomputable section
namespace Bounds563.Ramp
open Finset Filter Real Bounds563 Bounds563.Taylor Bounds563.Profile
open scoped Classical

variable {n m r t k j : ℕ} {α β c d p q u v x y z a b : ℝ}

open scoped Topology

theorem near_half (p : 0 < c) (h : c < 4/3) :
    ∀ᶠ α : ℝ in 𝓝[<] (1/2:ℝ), ∀ᶠ n : ℕ in atTop,
      c*log n < (1-2*α)^2 * (F n α:ℝ) := by
  let g := fun x : ℝ => 3/4 + 1/(1-(3*(1-2*x)/2)^2) * (1-2*x)^2 * (27/160)
  have t : ContinuousAt (fun x => c*g x) (1/2:ℝ) := by
    unfold g
    fun_prop (disch := norm_num)
  have l : c*g (1/2) < 1 := by unfold g;norm_num;linarith
  have f : ∀ᶠ α in 𝓝[<] (1/2:ℝ), c*g α < 1 :=
    (t.tendsto.eventually (gt_mem_nhds l)).filter_mono nhdsWithin_le_nhds
  have w : ∀ᶠ α in 𝓝[<] (1/2:ℝ), 1/6 < α :=
    (show ∀ᶠ α in 𝓝 (1/2:ℝ), 1/6 < α from lt_mem_nhds
      (by norm_num : (1:ℝ)/6 < 1/2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [w,f,eventually_mem_nhdsWithin] with α a b d
  change α < 1/2 at d
  have e : 0 < (1-2*α)^2 := pow_pos (by linarith) _
  have j : c/(1-2*α)^2 * charge (3*(1-2*α)/2) < 1 := by
    rw [show charge (3*(1-2*α)/2) = (1-2*α)^2*g α by unfold charge g;ring,
      ← mul_assoc,div_mul_cancel₀ _ e.ne']
    exact b
  filter_upwards [lower a d (div_pos p e) j] with n y
  rw [div_mul_eq_mul_div] at y
  exact (div_lt_iff₀' e).mp y
#print axioms near_half
end Bounds563.Ramp
