import ErdosGraph3.EvenStarAvoid

/-!
# One round for each pair of halves

A packing on two n-sets, together with a colouring of a
single 2n-set, yields a colouring on 2dn vertices. Restrict
the twisted cubic packing to obtain the prime power version.
-/

noncomputable section
namespace Bounds555.Star
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {V W C : Type} {d k m n q : ℕ} [NeZero d]

theorem lift [Fintype V] [Fintype C] (h : Packing d V V C)
    (z : n ≤ Fintype.card V) (e : Admits d (2*n) k) :
    Admits d (d*(2*n)) (d*Fintype.card C+k) := by
  obtain ⟨f,w⟩ := h
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card V by simpa)
  let g : Fin n → Fin n → C := fun a b => f (i a) (i b)
  have a (c) : Flat (fun x y => g x y = c) d := by
    intro p l b t j r
    exact i.injective (w c (p := i ∘ p) (l := i ∘ l) b (i.injective.comp t) j r)
  have l := (across a).product (k := k) (by simpa using e)
  simpa using l

theorem step (u : 2 ≤ d) (y : d ≤ 5)
    (h : IsPrimePow q) (b : n ≤ q^5) (w : Admits d (2*n) k) :
    Admits d (d*(2*n)) (d*q^4+k) := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  have a : n ≤ Fintype.card (Twist.Point F) := by
    simp only [Twist.Point,Fintype.card_prod,s]
    convert b using 1
    ring
  have l := lift (Twist.square (F := F) u y) a w
  rw [show Fintype.card (Twist.Index F) = q^4 by simp [Twist.Index,s];ring] at l
  exact l
#print axioms lift
#print axioms step
end Bounds555.Star
