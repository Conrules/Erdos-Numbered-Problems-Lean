import ErdosGraph3.CubeTransfer
import ErdosGraph3.CubeFiniteState

/-!
# An edit threshold independent of the degree and state space

The order of quantifiers is the point here. For each ε one may
fix the edit tolerance before choosing the degree, monoid, or
resolution. The dimension threshold and the guaranteed proportion
of full squares may depend on the later choices.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter

theorem uniform_edits (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (M : Type) [AddCommMonoid M] (D : Gauge M)
      (ρ : ℝ), 0 < ρ → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → D.Regular k ρ δ K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨γ,hγ,t⟩ := erdos_86_uniform ε he
  refine ⟨γ/2,by positivity,?_⟩
  intro k M _ D ρ hρ
  obtain ⟨τ,η,ht,hη,v⟩ := t k M D ρ hρ
  refine ⟨η,hη,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with n s hn H K h g a b c
  exact s H H h h (a.transfer hn h g c (by linarith)) b
    (by rw [edits_zero,Nat.cast_zero]; positivity)

theorem uniform_finite (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (M : Type) [AddCommMonoid M] [Fintype M],
      ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → StateRule M k K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨δ,hδ,t⟩ := uniform_edits ε he
  refine ⟨δ,hδ,?_⟩
  intro k M _ _
  obtain ⟨η,hη,e⟩ := t k M (discrete M) (1/2) (by norm_num)
  refine ⟨η,hη,?_⟩
  filter_upwards [e] with _ v H K h g a
  exact v H K h g (a.regular hδ.le)

theorem uniform_degree (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → DegreeAtMost d K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨δ,hδ,t⟩ := uniform_finite ε he
  refine ⟨δ,hδ,?_⟩
  intro d
  obtain ⟨η,hη,e⟩ := t d (ZMod 2)
  refine ⟨η,hη,?_⟩
  filter_upwards [e] with n v H K h g a
  obtain ⟨z,u,w⟩ := a
  have b : StateRule (ZMod 2) d K := by
    refine ⟨z,fun _ => id,?_,?_⟩
    · exact fun i s => u i (mem_univ _) s (subset_univ _)
    · intro i x
      rw [w]
      rfl
  exact v H K h g b

#print axioms uniform_edits
#print axioms uniform_finite
#print axioms uniform_degree
end Bounds86
