import ErdosGraph3.EvenSplitReuse
import ErdosGraph3.EvenCircuitPacking

/-!
# Two equal parts

A colouring of the complete bipartite graph provides the
crossing palette. The same colouring fits inside both parts.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

def side : V ⊕ V → Bool
  | .inl _ => false
  | .inr _ => true

def opposite (f : V → V → C) : V ⊕ V → V ⊕ V → C
  | .inl x,.inr y => f x y
  | .inr y,.inl x => f x y
  | .inl x,.inl y => f x y
  | .inr x,.inr y => f x y

theorem cross {f : V → V → C}
    (h : ∀ c, (cycleGraph (2*d)).Free (graph (fun x l => f x l = c))) :
    Across d side (opposite f) := by
  constructor
  · rintro (x|x) (y|y) e <;> first | exact (e rfl).elim | rfl
  intro p i a c z
  apply h c
  refine from_wheel i ?_
  intro j
  have e := a j
  have w := z j
  cases h : p j <;> cases l : p (j+1) <;>
    rw [h,l] at e w <;> first | exact (e rfl).elim | exact w

theorem doubled [Fintype V] [Fintype C] (h : Paint d V V C)
    (u : Admits d (Fintype.card V) k) :
    Admits d (2*Fintype.card V) (Fintype.card C + k) := by
  obtain ⟨f,w⟩ := h
  have s : ∀ x y : V ⊕ V, side x = side y → Sum.elim id id x = Sum.elim id id y → x = y := by
    rintro (x|x) (y|y) <;> simp [side]
  simpa only [Fintype.card_sum,two_mul] using
    (cross w).bound (z := Sum.elim id id) s u

#print axioms cross
#print axioms doubled
end Bounds555
