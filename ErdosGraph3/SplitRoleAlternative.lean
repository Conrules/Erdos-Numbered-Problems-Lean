import ErdosGraph3.SplitRoleComparison
import ErdosGraph3.SplitRoleSimultaneous

/-!
# A low-cost comparison or simultaneous control

Finite form of the score comparison in Section 8.2 of Alweiss,
Hexagon 2612.02598v2. The comparison experiments, their projections,
the clipped mean and the floor estimates remain explicit inputs.
The conclusion produces either an actual probability with low
relative entropy plus adjustment or a common good event.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {X : Type*} [Fintype X] {μ : X → ℝ} {m : ℕ} {A : ℝ}

variable {I : Type*} {T : I → Type*} [∀ i, Fintype (T i)]

variable [Fintype I] {τ : ℝ} {s : Finset I}

variable {J : Type*} {S : Finset J} {a : J → Scope T} {v : X → J → ℝ}
  {G : X → Prop} {f : X → ℝ} {σ δ K H D L Z : ℝ}

theorem alternative (pn : ∀ x, 0 ≤ μ x) (r : ∀ i, T i)
    (kd : 0 ≤ K) (dp : 0 < D) (zt : 0 ≤ Z) (tp : 0 < τ) (ts : τ ≤ 1)
    (except : event μ (fun x => ¬G x) ≤ δ)
    (count : δ + testsCost T 3 * τ ≤ σ)
    (floor : ∀ x, G x → ∀ j ∈ S, -Z ≤ v x j)
    (agree : ∀ x, G x → f x = ∑ j ∈ S, v x j)
    (low : ∀ x, -K ≤ f x - L) (mean : ∑ x, μ x * (f x - L) ≤ H)
    (tr : ∀ u : Finset I, u.card ≤ 3 → ∀ q, Trial L τ (event μ (failure G S a v L u q)))
    (size : ∀ u h q, (tr u h q).k ≤ m) (budget : (m:ℝ) * log (8/τ) ≤ A) :
    (∃ u h q, (tr u h q).discount A) ∨
    event μ (fun x => ¬ simultaneous G S a v L D Z x) ≤ σ + (H + K * σ)/D := by
  by_cases h : ∃ u j q, (tr u j q).discount A
  · exact Or.inl h
  right
  refine success pn r kd dp zt tp.le except count floor agree low mean ?_
  intro u j q
  exact le_of_not_gt fun w => h ⟨u,j,q,(tr u j q).move tp ts (size u j q) budget w⟩

#print axioms alternative
end Bounds562.Role
