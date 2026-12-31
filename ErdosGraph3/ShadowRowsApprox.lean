import ErdosGraph3.ShadowRowsRefine

/-!
# Weak approximation using boundedly many rows

For kδ² > 1 the row means on a partition with at most
2^k classes approximate the matrix to error δn² in the
norm from ℓ∞ to ℓ₁. The argument only uses finite sums.
-/

noncomputable section
namespace Bounds1178.Rows
open Finset SimpleGraph Bounds810 Bounds1178.Energy Filter
open scoped Classical

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {L : V → X} {A : Finset V} {W U : V → V → ℝ} {f g : V → ℝ}
  {h k n : ℕ} {δ ε b : ℝ}

theorem iterate (G : SimpleGraph V) (p : 0 < δ) (k : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (L : V → X), Fintype.card X ≤ 2^k ∧
      (Close G (rows G L) δ ∨ (k:ℝ)*δ^2*(order V)^2 ≤ fit G (rows G L)) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => (),by simp,Or.inr ?_⟩
    simpa using fit_nn G (fun _ => ())
  | succ k ih =>
    obtain ⟨X,t,L,m,u⟩ := ih
    by_cases q : Close G (rows G L) δ
    · exact ⟨X,t,L,m.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)),Or.inl q⟩
    obtain ⟨L',c⟩ := refine_once L p q
    refine ⟨X × Bool,inferInstance,L',?_,Or.inr ?_⟩
    · rw [Fintype.card_prod,Fintype.card_bool,pow_succ]
      exact Nat.mul_le_mul_right 2 m
    · push_cast
      linarith only [c,u.resolve_left q]

theorem approximate (G : SimpleGraph V) (p : 0 < δ) (a : 1 < (k:ℝ)*δ^2)
    (m : 0 < order V) :
    ∃ (X : Type) (_ : Fintype X) (L : V → X),
      Fintype.card X ≤ 2^k ∧ Close G (rows G L) δ := by
  obtain ⟨X,t,L,b,u⟩ := iterate G p k
  refine ⟨X,t,L,b,u.resolve_right ?_⟩
  intro q
  have w := mul_lt_mul_of_pos_right a (pow_pos m 2)
  linarith only [q,w,fit_upper G (rows G L)]

#print axioms iterate
#print axioms approximate
end Bounds1178.Rows
