import ErdosGraph3.GapSpencerBudget

/-!
# An explicit finite lower bound in problem 1029

Substitute the forcing order into the local-lemma
criterion to obtain the strict real-valued lower bound.
No asymptotic error terms occur.
-/

noncomputable section
namespace RamseyGaps.Spencer
open Finset Filter Real
open scoped Classical

variable {k l m n N : ℕ} {x t y u a b : ℝ}

lemma trivial_size (p : 1 ≤ k) : k ≤ diag k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h : Avoid (⊥ : SimpleGraph (Fin m)) univ m m := by
    constructor <;> intro T _ _ <;> simpa using card_le_univ T
  have r := h.small
  rw [card_univ,Fintype.card_fin] at r
  exact r

theorem finite_bound (p : 3 ≤ k) (l : 4 ≤ x) (c : correction k ≤ x) :
    2 + scale k * (k-x) < (diag k:ℝ) := by
  have a : 3 ≤ diag k := p.trans (trivial_size (by omega))
  have b : (3:ℝ) ≤ diag k := by exact_mod_cast a
  by_contra! h
  have t : 0 < scale k * (k-x) := by linarith
  have r : x < k := sub_pos.mp (pos_of_mul_pos_right t (scale_pos _).le)
  have j : ((diag k-2:ℕ):ℝ) ≤ scale k * (k-x) := by
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
    linarith
  exact (Nat.lt_irrefl _) (criterion p l r c j)

theorem explicit (p : 3 ≤ k) :
    2 + √2 / exp 1 * 2^((k:ℝ)/2) *
      (k - max 4 (3/2 * log k + 3 - log 2 - log (2*π)/2)) < (diag k:ℝ) :=
  finite_bound p (le_max_left _ _) (le_max_right _ _)
#print axioms trivial_size
#print axioms finite_bound
#print axioms explicit
end RamseyGaps.Spencer
