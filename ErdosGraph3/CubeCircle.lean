import ErdosGraph3.CubeCompact
import ErdosGraph3.CubeUniform
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Real polynomial phases on the circle

In this example coefficients are arbitrary real numbers modulo one.
In each direction choose the retained edges by whether the phase
is in a closed arc, represented as a ball for the circle metric.
The fraction of states in a boundary band of fixed width must
be small on average. Its allowable size, and the allowable fraction
of subsequent edits, can be chosen before the degree or band width.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter

theorem uniform_balls (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (M : Type) [SeminormedAddCommGroup M] [CompactSpace M]
      (ρ : ℝ), 0 < ρ → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → BallRule M k ρ δ K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨δ,hδ,t⟩ := uniform_edits ε he
  refine ⟨δ,hδ,?_⟩
  intro k M _ _ ρ hρ
  obtain ⟨η,hη,u⟩ := t k M (metricGauge M) ρ hρ
  refine ⟨η,hη,?_⟩
  filter_upwards [u] with _ v H K h g a
  exact v H K h g a.boundary.regular

theorem erdos_86_circle (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (ρ : ℝ), 0 < ρ → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → BallRule (AddCircle (1 : ℝ)) k ρ δ K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨δ,hδ,t⟩ := uniform_balls ε he
  refine ⟨δ,hδ,?_⟩
  intro k
  exact t k (AddCircle (1 : ℝ))

#print axioms uniform_balls
#print axioms erdos_86_circle
end Bounds86
