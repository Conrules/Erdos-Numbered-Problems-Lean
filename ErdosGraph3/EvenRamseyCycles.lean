import ErdosGraph3.EvenRamseyBase

/-!
# The cycle predicate on residue classes

Compare cyclic sequences, Mathlib graph copies and the
modular adjacency predicate in Formal Conjectures for #555.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

def CycleAdj (d : ℕ) (a b : Fin (2*d)) :=
  (a.val+1) % (2*d) = b.val ∨ (b.val+1) % (2*d) = a.val

lemma step_iff (a b : Fin (2*d)) : (a.val+1) % (2*d) = b.val ↔ a+1 = b := by
  have z := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [Fin.ext_iff,plus_one (by omega)]

lemma step_cases (a b : Fin (2*d)) :
    CycleAdj d a b ↔ a+1 = b ∨ b+1 = a := or_congr (step_iff _ _) (step_iff _ _)

lemma aux_adj [NeZero m] (h : 2 ≤ m) (a b : Fin m) :
    (cycleGraph m).Adj a b ↔ a+1 = b ∨ b+1 = a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [cycleGraph_adj,sub_eq_iff_eq_add',sub_eq_iff_eq_add']
  exact or_comm.trans (or_congr eq_comm eq_comm)

lemma adj_cases (a b : Fin (2*d)) :
    (cycleGraph (2*d)).Adj a b ↔ a+1 = b ∨ b+1 = a :=
  aux_adj (by have := Nat.pos_of_ne_zero (NeZero.ne d);omega) _ _

lemma from_wheel {G : SimpleGraph V} {v : Fin (2*d) → V}
    (u : Injective v) (g : Wheel G v) : cycleGraph (2*d) ⊑ G := by
  refine ⟨⟨⟨v,?_⟩,u⟩⟩
  intro i j h
  rcases (adj_cases i j).mp h with rfl|rfl
  · exact g i
  exact (g j).symm

theorem compatible :
    Forces d n k ↔
      ∀ f : Fin n → Fin n → Fin k, (∀ x y, f x y = f y x) →
        ∃ p : Fin (2*d) → Fin n, Injective p ∧
          ∃ c, ∀ i j, CycleAdj d i j → f (p i) (p j) = c := by
  constructor
  · intro h f s
    obtain ⟨p,u,c,t⟩ := h f s
    refine ⟨p,u,c,?_⟩
    intro i j h
    rcases (step_cases i j).mp h with rfl|rfl
    · exact t i
    exact (s _ _).trans (t j)
  intro h f s
  obtain ⟨p,u,c,t⟩ := h f s
  exact ⟨p,u,c,fun i => t i _ ((step_cases _ _).mpr (.inl rfl))⟩

#print axioms step_cases
#print axioms adj_cases
#print axioms from_wheel
#print axioms compatible
end Bounds555
