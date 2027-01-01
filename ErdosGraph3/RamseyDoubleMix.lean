import ErdosGraph3.RamseyObstructionExact
import Mathlib.Data.Finset.Sum

/-!
# Alternation on edges meeting two blocks

For r at least three, colour crossing r-edges by the parity
of their size in the second block. A homogeneous set of size
greater than r has at most one vertex in one of the blocks.
In the exceptional case the parity determines its colour.
-/

noncomputable section
namespace Bounds562.Step.Two
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {α β : Type} {k m n r i j s t : ℕ} {z : Bool}
  {c : Finset α → Bool} {d : Finset β → Bool} {S : Finset (α ⊕ β)}

def bit (i : ℕ) := decide (i%2 = 1)

def mix (c : Finset α → Bool) (d : Finset β → Bool) (E : Finset (α ⊕ β)) :=
  if #E.toRight = 0 then c E.toLeft
  else if #E.toLeft = 0 then d E.toRight else bit #E.toRight

lemma inside_left (h : MonoOn r (mix c d) S z) : MonoOn r c S.toLeft z := by
  intro A x y
  have o := h (A.disjSum ∅) (disjSum_subset.mpr ⟨x,empty_subset _⟩)
    (by simp [y])
  simpa only [mix,toRight_disjSum,toLeft_disjSum,card_empty,if_true] using o

lemma inside_right (p : 0 < r) (h : MonoOn r (mix c d) S z) :
    MonoOn r d S.toRight z := by
  intro B x y
  have o := h ((∅ : Finset α).disjSum B) (disjSum_subset.mpr ⟨empty_subset _,x⟩)
    (by simp [y])
  simpa only [mix,toRight_disjSum,toLeft_disjSum,card_empty,if_true,if_false,y,p.ne'] using o

lemma cross (h : MonoOn r (mix c d) S z) (p : 0 < i) (q : i < r)
    (a : i ≤ #S.toRight) (b : r-i ≤ #S.toLeft) : bit i = z := by
  obtain ⟨A,u,x⟩ := exists_subset_card_eq b
  obtain ⟨B,v,y⟩ := exists_subset_card_eq a
  have o := h (A.disjSum B) (disjSum_subset.mpr ⟨u,v⟩)
    (by rw [card_disjSum,x,y]; omega)
  simpa [mix,x,y,p.ne',show r-i ≠ 0 by omega] using o

theorem narrow (g : 3 ≤ r) (w : r < #S) (h : MonoOn r (mix c d) S z) :
    #S.toLeft ≤ 1 ∨ #S.toRight ≤ 1 := by
  have u := card_toLeft_add_card_toRight (u := S)
  by_contra! b
  let i := min (#S.toRight-1) (r-2)
  have x := cross h (i := i) (by unfold i; omega) (by unfold i; omega)
    (by unfold i; omega) (by unfold i; omega)
  have y := cross h (i := i+1) (by unfold i; omega) (by unfold i; omega)
    (by unfold i; omega) (by unfold i; omega)
  have e := x.trans y.symm
  unfold bit at e
  have t : i%2 = 1 ↔ (i+1)%2 = 1 := by simpa using congrArg (· = true) e
  omega

#print axioms cross
#print axioms narrow
end Bounds562.Step.Two
