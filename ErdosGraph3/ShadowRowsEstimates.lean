import ErdosGraph3.ShadowRowsWeighted
import ErdosGraph3.ShadowRowsTest
import ErdosGraph3.ShadowRowsApprox

/-!
# Three simultaneous estimates for a system of links

The approximation preserves the degree and triangle
statistics up to δn³ and 2δn³ respectively in the needed
directions. Its weighted sum of squares costs at most
κ/(2h) times the degree second moment plus δn³.
-/

noncomputable section
namespace Bounds1178.Rows
open Finset SimpleGraph Bounds810 Bounds1178.Energy Filter
open scoped Classical

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {L : V → X} {A : Finset V} {W U : V → V → ℝ} {f g : V → ℝ}
  {h κ k n : ℕ} {δ ε b : ℝ}

structure Estimates (G : SimpleGraph V) (h κ : ℕ) (δ : ℝ) (W : V → V → ℝ) : Prop where
  linear : moment G ≤ first G W + δ*(order V)^3
  square : second G W ≤ rate h κ * moment G + δ*(order V)^3
  triangle : mixed G W W ≤ triangles G + 2*δ*(order V)^3

theorem estimate_of (p : 0 < δ) (a : 1 < (k:ℝ)*δ^2) (m : 0 < order V)
    (u : Energy.Uniform G h κ 0 (δ/2^k * (order V)^2)) :
    ∃ W : V → V → ℝ, Estimates G h κ δ W := by
  obtain ⟨X,t,L,b,c⟩ := approximate G p a m
  refine ⟨rows G L,c.first_bound,?_,c.tri (rows_unit G L)⟩
  apply (weighted_rows u (by positivity) L).trans
  refine add_le_add le_rfl ?_
  have q : (Fintype.card X:ℝ) ≤ 2^k := by exact_mod_cast b
  refine (mul_le_mul_of_nonneg_right q (by positivity)).trans ?_
  rw [mul_left_comm,← mul_assoc ((2:ℝ)^k),mul_div_cancel₀ _ (by positivity)]
  exact le_of_eq (by ring)

theorem approximate_system (q : 1 ≤ h) (p : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (B : Fin n → Fin n → Finset (Fin n)),
      System G B h κ → ∃ W, Estimates G h κ δ W := by
  obtain ⟨k,w⟩ := exists_nat_gt (1/δ^2)
  have a := (div_lt_iff₀ (show 0 < δ^2 by positivity)).mp w
  filter_upwards [all_scores (κ := κ) q (show 0 < δ/2^k by positivity),eventually_ge_atTop 1]
    with n y m
  intro G B u
  have z : order (Fin n) = (n:ℝ) := by simp [order]
  apply estimate_of p a (by rw [z]; exact_mod_cast (show 0 < n from m))
  rw [z]
  exact y G B u

#print axioms estimate_of
#print axioms approximate_system
end Bounds1178.Rows
