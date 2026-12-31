import ErdosGraph3.EvenCliqueGain

/-!
# Retaining an arbitrary number of lines

Restrict the unreplicated part to any cardinality. Averaging
over colours still works with the exact number of retained
vertices. This avoids a loss from rounding to whole directions.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

theorem Panels.shrink (h : Panels k P L A) {i : B → P} (u : Injective i) :
    Panels k B L A := by
  obtain ⟨f,h⟩ := h
  refine ⟨fun x l => f (i x) l,?_⟩
  intro c j _ b d p l a z
  exact h c j b d (p := i ∘ p) (l := l) a (u.comp z)

theorem Panels.partial_bound [Fintype P] [Fintype L] [Fintype A] [Nonempty A] [NeZero k]
    (h : Panels k P L A) (w : t < k) (z : Fintype.card L = q * Fintype.card A)
    (d : m ≤ Fintype.card P) (b : m + Fintype.card L * t ≤ n) :
    m*q*t + Fintype.card L * t.choose 2 ≤ ex n k := by
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card P by simpa)
  have e := (h.shrink i.injective).total (n := n) w (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin,z] at e
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := A))
  rw [z]
  convert e using 1
  ring

theorem interpolate {D : Type} [AddGroup A] [Fintype A] [Fintype D] [Fintype P] [NeZero k]
    {f : P → D → A}
    (h : ∀ j : ℕ, [NeZero j] → 2 ≤ j → j ≤ k → Reduced f j)
    (w : t < k) (z : Fintype.card P = q * Fintype.card A)
    (d : m ≤ Fintype.card D * Fintype.card A) (b : m + Fintype.card P * t ≤ n) :
    m*q*t + Fintype.card P * t.choose 2 ≤ ex n k :=
  (dual h).partial_bound w z (by rwa [Fintype.card_prod]) b

#print axioms Panels.shrink
#print axioms Panels.partial_bound
#print axioms interpolate
end Bounds572.Clique
