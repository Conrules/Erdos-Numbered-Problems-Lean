import ErdosGraph3.EvenRamseyThreshold

/-!
# Ramsey numbers and avoiding colourings

The Ramsey number uses the half-length first and the number
of colours second. The avoidance criterion works at every
order below the threshold.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

theorem Admits.lt (u : 2 ≤ d) (h : Admits d n k) : n < ramsey d k := by
  by_contra! e
  exact (not_forces.mpr (h.mono e le_rfl)) (least u k).1

theorem admits_iff (u : 2 ≤ d) : Admits d n k ↔ n < ramsey d k :=
  ⟨Admits.lt u,fun e => not_forces.mp (fun w => e.not_ge ((least u k).2 w))⟩

theorem ramsey_mono (u : 2 ≤ d) (v : k ≤ r) : ramsey d k ≤ ramsey d r := by
  by_contra! h
  exact (lt_irrefl _ (((admits_iff u).mpr h).mono le_rfl v |>.lt u))

theorem standard (u : 2 ≤ d) (k : ℕ) :
    IsLeast {m : ℕ | ∀ f : Fin m → Fin m → Fin k, (∀ x y, f x y = f y x) →
      ∃ p : Fin (2*d) → Fin m, Injective p ∧
        ∃ c, ∀ i j, CycleAdj d i j → f (p i) (p j) = c} (ramsey d k) := by
  simp_rw [← compatible]
  exact least u k

theorem base (u : n < 2*d) (v : 0 < k) : Admits d n k := by
  refine ⟨fun _ _ => ⟨0,v⟩,fun _ _ => rfl,?_⟩
  intro p i
  have y := Fintype.card_le_of_injective _ i
  simp only [Fintype.card_fin] at y
  exact (u.not_ge y).elim

#print axioms Admits.lt
#print axioms admits_iff
#print axioms ramsey_mono
#print axioms standard
#print axioms base
end Bounds555
