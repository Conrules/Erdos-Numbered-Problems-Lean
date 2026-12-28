import ErdosGraph3.CubeSecondGraph

/-!
# Erdős 86 with a quadratic edit radius

At density 1/2 + ε one can change θ² of all cube edges for any
0 < θ ≤ 1/2 with 2θ - θ² < ε. In particular ε²/4 works in the
entire nonvacuous range. The positive square fraction is for
the graph after edits, with no condition on its own algebraic
degree. The dimension threshold may depend on the reference
class but the edit radius does not.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter

theorem erdos_86_tangent (ε δ θ : ℝ) (ha : 0 < θ) (hb : 2*θ ≤ 1)
    (gap : θ + (1/θ - 1)*δ < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (k : ℕ) (M : Type) [AddCommMonoid M] (D : Gauge M) (ρ : ℝ), 0 < ρ →
      ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → D.Regular k ρ γ K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨N,pn,hv,p⟩ := choose_scale ha gap
  let B := blockSize N + 2
  have l : blockSize N ≤ B := by unfold B; omega
  have v : 2 ≤ B := by unfold B; omega
  have pb : 0 < penalty N B := by unfold penalty; positivity
  refine ⟨(penalty N B)⁻¹,inv_pos.mpr pb,?_⟩
  intro k M _ D ρ hρ
  obtain ⟨m,pm,r,hr,e⟩ := calibrate_second D hρ pn v l ha hb hv k
  have u : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have b : 0 < penalty N m := by unfold penalty; positivity
  have w : 0 < (m - (1 : ℝ)) * penalty N m := mul_pos (sub_pos.mpr u) b
  have py : 0 < 8 / ((m - (1 : ℝ)) * penalty N m) := div_pos (by norm_num) w
  refine ⟨_,py,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn H K h g a d y
  have z := e.graph ha hb hr.le pb pm hn h g a p d y
  rw [← div_le_iff₀' w,← div_mul_eq_mul_div] at z
  have q := lt_of_lt_of_le (mul_pos py (positive_cube_squares (pm.trans hn))) z
  exact ⟨z,cycle_of_positive_squares (by exact_mod_cast q)⟩

theorem erdos_86_edit_radius (ε θ : ℝ) (ha : 0 < θ) (hb : 2*θ ≤ 1)
    (gap : 2*θ - θ^2 < ε) :
    ∀ (k : ℕ) (M : Type) [AddCommMonoid M] [Fintype M],
      ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → StateRule M k K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ θ^2 * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  have x : θ + (1/θ - 1)*θ^2 < ε := by
    have w : θ + (1/θ - 1)*θ^2 = 2*θ-θ^2 := by field_simp; ring
    rwa [w]
  obtain ⟨γ,hγ,t⟩ := erdos_86_tangent ε (θ^2) θ ha hb x
  intro k M _ _
  obtain ⟨η,hη,e⟩ := t k M (discrete M) (1/2) (by norm_num)
  refine ⟨η,hη,?_⟩
  filter_upwards [e] with _ v H K h g a
  exact v H K h g (a.regular hγ.le)

theorem erdos_86_quadratic_edits (ε : ℝ) (he : 0 < ε) (u : ε ≤ 1) :
    ∀ (k : ℕ) (M : Type) [AddCommMonoid M] [Fintype M],
      ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → StateRule M k K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ ε^2/4 * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  rw [show ε^2/4 = (ε/2)^2 by ring]
  exact erdos_86_edit_radius ε (ε/2) (by positivity) (by linarith) (by nlinarith)

#print axioms erdos_86_tangent
#print axioms erdos_86_edit_radius
#print axioms erdos_86_quadratic_edits
end Bounds86
