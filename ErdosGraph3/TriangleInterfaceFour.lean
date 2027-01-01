import ErdosGraph3.TriangleInterfaceTriple

/-!
# At most four doubled labels

Five doubled labels would have degree sum at least eight
by the orientation and at most six by the independent
triple. Consequently at most four labels can be doubled.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

variable (h : Rule G X H Y F)
include h

theorem Rule.no_five (a : D ⊆ doubles F X) (t : #D = 5) : False := by
  have b := h.directions a t
  have r := h.paired a
  have g : Limited G D 2 := h.old.restrict fun _ i => original (a i)
  have y := b.degree t g r
  apply h.triple a t
  intro I p c
  by_contra! v
  obtain ⟨A,j,l⟩ := exists_subset_card_eq (show 3 ≤ #I from v)
  have i := j.trans p
  have e := c.subset (Finset.coe_subset.mpr j)
  have w := Nat.add_le_add (r.last i e l t) (r.first i e l)
  rw [sum_sdiff i] at w
  omega

theorem Rule.at_most_four : #(doubles F X) ≤ 4 := by
  by_contra! g
  obtain ⟨D,a,t⟩ := exists_subset_card_eq (show 5 ≤ #(doubles F X) from g)
  exact h.no_five a t

#print axioms Rule.no_five
#print axioms Rule.at_most_four
end Bounds544.Interface
