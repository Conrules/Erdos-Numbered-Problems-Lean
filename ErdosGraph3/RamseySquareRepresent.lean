import ErdosGraph3.RamseyLevelLimit

/-!
# Choosing one point per part and keeping selected repeats

For a map on a finite set choose representatives of the image.
If the number of unused elements is at least e, keep e of them
and narrow down the list of represented parts while retaining
all parts used by those extra points.
-/

noncomputable section
namespace Bounds562.Step.Square
open Finset Bounds86
open scoped Classical

variable {V I : Type} {f : V → I} {S T U : Finset V} {D : Finset I}
  {k m n r d e l s : ℕ} {i j : I}

lemma representatives (a : D ⊆ S.image f) :
    ∃ U ⊆ S, U.image f = D ∧ #U = #D := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,rfl⟩
  | @insert i D h ih =>
    obtain ⟨b,l⟩ := insert_subset_iff.mp a
    obtain ⟨x,q,rfl⟩ := mem_image.mp b
    obtain ⟨U,y,v,m⟩ := ih l
    have e : x ∉ U := fun w => h (v ▸ mem_image_of_mem f w)
    exact ⟨insert x U,insert_subset q y,by rw [image_insert,v],
      by rw [card_insert_of_notMem e,card_insert_of_notMem h,m]⟩

theorem repeat_image (a : e ≤ d) (b : d ≤ #(S.image f)) (w : #(S.image f)+e ≤ #S) :
    ∃ E ⊆ S, #E = d+e ∧ #(E.image f) = d := by
  obtain ⟨R,j,x,c⟩ := representatives (show S.image f ⊆ S.image f from Subset.rfl)
  obtain ⟨T,g,h⟩ := exists_subset_card_eq
    (show e ≤ #(S \ R) by rw [card_sdiff_of_subset j]; omega)
  have o := g.trans sdiff_subset
  have v : T.image f ⊆ R.image f := by rw [x]; exact image_subset_image o
  obtain ⟨D,y,l,m⟩ := exists_subsuperset_card_eq v
    (card_image_le.trans (h.le.trans a)) (x.symm ▸ b)
  obtain ⟨U,i,z,t⟩ := representatives l
  have q : Disjoint U T := disjoint_left.mpr fun _ r s => (mem_sdiff.mp (g s)).2 (i r)
  exact ⟨U ∪ T,union_subset (i.trans j) o,
    by rw [card_union_of_disjoint q,t,m,h],
    by rw [image_union,z,union_eq_left.mpr y,m]⟩

#print axioms representatives
#print axioms repeat_image
end Bounds562.Step.Square
