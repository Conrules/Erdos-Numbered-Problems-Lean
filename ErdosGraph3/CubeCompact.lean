import ErdosGraph3.CubeMetric

/-!
# Decision rules on compact seminormed groups

For every fixed excess and degree the fraction γ below is chosen
before the group and the distance ρ. An input is exceptional if
some point at distance at most ρ is assigned a different Boolean
output in that direction. Only the mean exceptional probability
across directions is bounded.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter

theorem erdos_86_compact (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (M : Type) [SeminormedAddCommGroup M] [CompactSpace M]
      (ρ : ℝ), 0 < ρ → ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → BoundaryRule M k ρ γ K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨γ,hγ,u⟩ := erdos_86_additive k ε he
  refine ⟨γ,hγ,?_⟩
  intro M _ _ ρ hρ
  obtain ⟨δ,η,a,b,t⟩ := u M (metricGauge M) ρ hρ
  refine ⟨δ,η,a,b,?_⟩
  filter_upwards [t] with _ x H K h g z
  exact x H K h g z.regular

variable {M : Type} [SeminormedAddCommGroup M] {n k : ℕ} {H : Graph n}
  {ρ γ : ℝ}

def ballRead (c : M) (r : ℝ) (z : M) : ZMod 2 :=
  if dist z c ≤ r then 1 else 0

theorem changing_ball {c z : M} {r : ℝ} (h : changing ρ (ballRead c r) z) :
    |dist z c - r| ≤ ρ := by
  obtain ⟨w,u,e⟩ := h
  have x := dist_triangle z w c
  have y := dist_triangle w z c
  rw [dist_comm w z] at y
  unfold ballRead at e
  split_ifs at e <;> first | contradiction | (rw [abs_le]; constructor <;> linarith)

def BallRule (M : Type) [SeminormedAddCommGroup M] (k : ℕ)
    (ρ γ : ℝ) (H : Graph n) :=
  ∃ (a : ArrayOf (Fin n) M) (c : Fin n → M) (r : Fin n → ℝ),
    (∀ i, ∀ s : Finset (Fin n), i ∉ s → k < s.card → a i s = 0) ∧
    (∀ i x, edgeRule H i x = ballRead (c i) (r i) (state univ a i x)) ∧
    (∑ i, risk (fun j x => |dist (state univ a j x) (c j) - r j| ≤ ρ) i) ≤ γ * n

theorem BallRule.boundary (h : BallRule M k ρ γ H) : BoundaryRule M k ρ γ H := by
  obtain ⟨a,c,r,u,t,b⟩ := h
  refine ⟨a,(fun i => ballRead (c i) (r i)),u,t,le_trans ?_ b⟩
  apply sum_le_sum
  intro i _
  apply (uniform _).mono
  intro x
  by_cases p : changing ρ (ballRead (c i) (r i)) (state univ a i x)
  · rw [ind,if_pos p,ind,if_pos (changing_ball p)]
  · rw [ind,if_neg p]
    exact ind_nn _

#print axioms erdos_86_compact
#print axioms changing_ball
#print axioms BallRule.boundary
end Bounds86
