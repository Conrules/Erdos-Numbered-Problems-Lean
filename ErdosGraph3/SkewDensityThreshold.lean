import ErdosGraph3.SkewDensityInduced

/-!
# The least attainable threshold

A witness to failure of balance at exactly m vertices gives
a strict lower bound for the threshold.
-/

noncomputable section
namespace Bounds563
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

theorem exact_F (n : ℕ) (α : ℝ) :
    F n α = sInf {m | ∃ G : SimpleGraph (Fin n), balancedSubsets G m α} := by
  simp only [F,induced_iff]

lemma attained (n : ℕ) (α : ℝ) : ∃ G : SimpleGraph (Fin n), balanced G (F n α) α := by
  have l : balanced (⊥ : SimpleGraph (Fin n)) (n+1) α := by
    intro S h
    have v := card_le_univ S
    rw [Fintype.card_fin] at v
    omega
  exact Nat.sInf_mem (s := {m | ∃ G : SimpleGraph (Fin n), balanced G m α})
    ⟨_,⊥,l⟩

theorem bound_of_forcing (h : ∀ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n),
    #S = m ∧ (mass G S ≤ α * (#S:ℝ) * (#S-1) ∨
      mass Gᶜ S ≤ α * (#S:ℝ) * (#S-1))) : m < F n α := by
  obtain ⟨G,b⟩ := attained n α
  obtain ⟨S,s,e⟩ := h G
  by_contra! g
  obtain ⟨p,q⟩ := b S (g.trans_eq s.symm)
  exact e.elim p.not_ge q.not_ge
#print axioms exact_F
#print axioms attained
#print axioms bound_of_forcing
end Bounds563
