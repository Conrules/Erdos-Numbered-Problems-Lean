import ErdosGraph3.CubeStateGraph
import ErdosGraph3.CubePatternLimit

/-!
# Robust Erdős 86 for additive states with finite covers

First choose γ depending only on the excess. Then choose the degree,
the state space and the resolution ρ at which all but a
γ-fraction of the inputs are stable. Finally choose the edit and
supersaturation constants. This order matters for states whose
values are not discrete.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter

theorem erdos_86_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (k : ℕ) (M : Type) [AddCommMonoid M] (D : Gauge M) (ρ : ℝ), 0 < ρ →
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → D.Regular k ρ γ K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨N,t⟩ := exists_nat_gt (12 / (2 * ε))
  have hN : 0 < (N : ℝ) := lt_trans (by positivity) t
  have pn : 0 < N := by exact_mod_cast hN
  have p : 12 ≤ (N : ℝ) * (2 * ε) := ((div_lt_iff₀ (by positivity)).mp t).le
  let B := N * limit 0 N + 2
  have l : N * limit 0 N ≤ B := by unfold B; omega
  have hb : 2 ≤ B := by unfold B; omega
  have pb : 0 < penalty N B := by unfold penalty; positivity
  refine ⟨(penalty N B)⁻¹,inv_pos.mpr pb,?_⟩
  intro k M _ D ρ hρ
  obtain ⟨m,pm,r,hr,e⟩ := calibrate D hρ pn hb l k
  have u : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have b : 0 < penalty N m := by unfold penalty; positivity
  have w : 0 < (m - (1 : ℝ)) * penalty N m := mul_pos (sub_pos.mpr u) b
  have py : 0 < 8 / ((m - (1 : ℝ)) * penalty N m) := div_pos (by norm_num) w
  refine ⟨(penalty N m)⁻¹,_,inv_pos.mpr b,py,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn H K h g a d y
  have c : penalty N m * edits H K ≤ (n : ℝ) * 2^(n-1) := by
    refine (mul_le_mul_of_nonneg_left y b.le).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ b.ne',one_mul]
  have z := e.graph hr.le pb pm hn h g a p d c
  rw [← div_le_iff₀' w,← div_mul_eq_mul_div] at z
  have q := lt_of_lt_of_le (mul_pos py (positive_cube_squares (pm.trans hn))) z
  exact ⟨z,cycle_of_positive_squares (by exact_mod_cast q)⟩

theorem erdos_86_additive (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (M : Type) [AddCommMonoid M] (D : Gauge M) (ρ : ℝ), 0 < ρ →
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → D.Regular k ρ γ K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨γ,hγ,h⟩ := erdos_86_uniform ε he
  exact ⟨γ,hγ,h k⟩

#print axioms erdos_86_uniform
#print axioms erdos_86_additive
end Bounds86
