import ErdosGraph3.EvenStarSeats

/-!
# Reading the colour of a crossing pair

The colour retains the round index and the base incidence
colour. Along a monochromatic walk the bit selecting the
component is constant.
-/

noncomputable section
namespace Bounds555.Star
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W C : Type} {d k m n q : ℕ}

def rounds (f : V → V → C) (x y : Site d V) :=
  if wins x y then (x.1,f x.2.2 y.2.2) else (y.1,f y.2.2 x.2.2)

def relation (f : V → V → C) (r : Fin d) (c : C) (x : V) (y : Fin d × V) :=
  y.1 ≠ r ∧ f x y.2 = c

variable {x y : Site d V} {r : Fin d} {c : C} {f : V → V → C}

lemma turn (e : x.1 ≠ y.1) : rounds f x y = rounds f y x := by
  rw [rounds,rounds,flip e]
  by_cases h : wins y x <;> simp [h]

lemma forward (e : x.1 ≠ y.1) (b : wins x y) (h : rounds f x y = (r,c)) :
    bit r x = bit r y ∧ (Bounds572.graph (relation f r c)).Adj (seat r x) (seat r y) := by
  rw [rounds,if_pos b,Prod.mk.injEq] at h
  obtain ⟨rfl,g⟩ := h
  refine ⟨same_bit b,?_⟩
  rw [seat,seat,if_pos rfl,if_neg e.symm]
  exact ⟨e.symm,g⟩

lemma join (e : x.1 ≠ y.1) (h : rounds f x y = (r,c)) :
    bit r x = bit r y ∧ (Bounds572.graph (relation f r c)).Adj (seat r x) (seat r y) := by
  by_cases b : wins x y
  · exact forward e b h
  have l := forward e.symm ((flip e.symm).mpr b) ((turn e.symm).trans h)
  exact ⟨l.1.symm,l.2.symm⟩
#print axioms turn
#print axioms forward
#print axioms join
end Bounds555.Star
