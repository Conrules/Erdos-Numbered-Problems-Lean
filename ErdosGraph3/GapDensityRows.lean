import ErdosGraph3.GapTraceRatio

/-!
# A lower bound at small orders

Colour by equality of row coordinates. This gives a
quadratic lower bound that handles the initial terms
before the local-lemma estimate is effective.
-/

noncomputable section
namespace RamseyGaps.Density
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

variable {c C : ℝ}

def rows (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj x y := x ≠ y ∧ x.1 = y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem quadratic (n : ℕ) : n^2 < diag (n+1) := by
  have g : Avoid (rows n) univ n n := by
    constructor
    · intro T _ c
      have b : Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) := by
        intro x i y j e
        by_contra h
        exact h (Prod.ext (c i j h).2 e)
      rw [←card_image_of_injOn b]
      simpa using card_le_univ (T.image Prod.snd)
    intro T _ c
    have b : Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) := by
      intro x i y j e
      by_contra h
      exact (c i j h).2 ⟨h,e⟩
    rw [←card_image_of_injOn b]
    simpa using card_le_univ (T.image Prod.fst)
  simpa [sq,diag] using g.small

lemma initial : diag 1 = 1 := by
  have b : diag 1 ≤ 1 := by simpa [diag] using R_choose 0 0
  exact Nat.le_antisymm b (Spencer.trivial_size le_rfl)
#print axioms quadratic
#print axioms initial
end RamseyGaps.Density
