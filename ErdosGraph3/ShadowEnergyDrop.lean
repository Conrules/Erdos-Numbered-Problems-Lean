import ErdosGraph3.ShadowEnergyAccumulate

/-!
# Improving the leading coefficient in a uniform estimate

For row sets of size at least δn the accumulated gain
pays for the improvement, once kδ ≥ 1. Small row sets
are covered by the additive error.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

lemma Uniform.drop (b : System G B h κ) (p : 1 ≤ h) (a : 0 < r)
    (d : 0 < δ) (k : ℕ) (w : 1 ≤ k*δ) (s : 2 ≤ r^2*δ*order V)
    (m : 4*(h:ℝ)*r ≤ ρ)
    (u : Uniform G h κ (ρ+r^4) (δ/2^k * (order V)^2)) :
    Uniform G h κ ρ (δ * (order V)^2) := by
  intro A v
  have n := order_nn V
  have hA := mass_nn A
  have c : 0 ≤ ρ := (show 0 ≤ 4*(h:ℝ)*r by positivity).trans m
  rcases le_total (mass A) (δ*order V) with t | t
  · exact (crude G h κ v A).trans (by
      linarith only [mul_le_mul_of_nonneg_left t n,
        show 0 ≤ ρ*order V*mass A by positivity])
  rcases le_or_gt (∑ x ∈ A, score G h κ (mean G A) x) (4*(h:ℝ)*r*order V*mass A) with e|e
  · apply (best G h κ v A).trans
    exact e.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m n) hA).trans
      (le_add_of_nonneg_right (by positivity)))
  have f : 2 ≤ r^2*mass A := by
    linarith only [s,mul_le_mul_of_nonneg_left t (sq_nonneg r)]
  obtain ⟨C,q,y⟩ := accumulate u (by positivity) b p a f e k
  have g : order V ≤ k*mass A := by
    linarith only [mul_le_mul_of_nonneg_right w n,
      mul_le_mul_of_nonneg_left t (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have j : r*order V ≤ mass C := y.elim id fun l => by
    linarith only [l,mul_le_mul_of_nonneg_left g a.le]
  have z := q.improve a j v
  rw [add_sub_cancel_right,← mul_assoc ((2:ℝ)^k),
    mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] at z
  exact z

#print axioms Uniform.drop
end Bounds1178.Energy
