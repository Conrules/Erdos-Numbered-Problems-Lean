import ErdosGraph3.TreePriceHeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The tree height is little-o of the square of the target

For any fixed positive density of levels per squared target size,
every colouring in this model eventually has a monochromatic set
of the target size. The quantifiers are uniform over the local rules.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}


open Bounds86 Finset

lemma rate : Tendsto (fun k : ℕ => 1/(1+2*log k)^(1/100000:ℝ)) atTop (𝓝 0) := by
  have p : Tendsto (fun k : ℕ => 1+2*log k) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k h
    change log k ≤ _
    linarith only [log_nonneg (by exact_mod_cast h : (1:ℝ) ≤ k)]
  exact tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).comp p)

theorem subquadratic {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, ε*(k:ℝ)^2 ≤ h →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S : Finset V}, Tree e c h S → Has c S k := by
  filter_upwards [rate.eventually (gt_mem_nhds p),eventually_ge_atTop (2:ℕ)] with k i j
  intro h v V I d e c S t
  by_contra g
  have l := height_coarse t j g
  have u := mul_le_mul_of_nonneg_left i.le (sq_nonneg (k:ℝ))
  rw [mul_one_div] at u
  linarith only [l,u,v]

theorem cube_limit {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, ε*(k:ℝ)^2 ≤ m →
      ∀ c : Finset (Cube.Word m) → Bool, Cube.LocalRule c →
        ∃ X, #X = k ∧ ∃ z, MonoOn 3 c X z := by
  filter_upwards [subquadratic p] with k i
  intro m v c g
  obtain ⟨X,_,u,w⟩ := i m v g.tree
  exact ⟨X,u,w⟩

#print axioms rate
#print axioms subquadratic
#print axioms cube_limit
end Bounds564.Profile
