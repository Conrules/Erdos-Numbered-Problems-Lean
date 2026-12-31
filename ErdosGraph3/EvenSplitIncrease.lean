import ErdosGraph3.EvenSplitDouble

/-!
# A finite recurrence for avoiding colourings

Restrict both sides of a bipartite packing before adding
the palette. This allows the two equal parts to be smaller
than the original incidence structure.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

theorem smaller [Fintype A] [Fintype B] (u : 2 ≤ d) (h : Packing d A B C)
    (x : n ≤ Fintype.card A) (y : n ≤ Fintype.card B) :
    Paint d (Fin n) (Fin n) C := by
  obtain ⟨f,h⟩ := h
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card A by simpa)
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card B by simpa)
  refine ⟨fun a b => f (i a) (j b),?_⟩
  intro c e
  obtain ⟨p,l,q,s,t⟩ := positions e
  have w : Polygon (fun a b => f a b = c) (i ∘ p) (j ∘ l) := q
  exact (j.injective.comp t).ne (next_ne u 0) (h c w (i.injective.comp s) 0 (0+1))

theorem increase [Fintype A] [Fintype B] [Fintype C]
    (u : 2 ≤ d) (h : Packing d A B C)
    (x : n ≤ Fintype.card A) (y : n ≤ Fintype.card B) (b : Admits d n k) :
    Admits d (2*n) (Fintype.card C + k) := by
  have z : Admits d (Fintype.card (Fin n)) k := by simpa
  simpa using doubled (smaller u h x y) z

def ScaleFamily (d : ℕ) [NeZero d] (m : ℕ) :=
  ∀ q : ℕ, IsPrimePow q → ∀ n k : ℕ, n ≤ q^(m+1) → Admits d n k →
    Admits d (2*n) (q^m + k)

#print axioms smaller
#print axioms increase
end Bounds555
