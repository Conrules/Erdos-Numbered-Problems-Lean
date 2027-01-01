import ErdosGraph3.RamseyShapeForm
import ErdosGraph3.RamseyShapeTrim

/-!
# Realizing minor trees and tracing the splitting levels

The realization of a minor uses a subset of leaves of the
original set. A split contributes its root coordinate in addition
to the two sets of lower splitting levels.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L R A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

theorem Minor.realize (h : Minor u t) (f : Form S t) : ∃ T ⊆ S, Form T u := by
  induction h generalizing S with
  | refl => exact ⟨_,Subset.rfl,f⟩
  | left _ ih =>
    rw [Form] at f
    obtain ⟨_,_,_,_,rfl,l,_⟩ := f
    obtain ⟨U,i,g⟩ := ih l
    exact ⟨U,i.trans subset_union_left,g⟩
  | right _ ih =>
    rw [Form] at f
    obtain ⟨_,_,_,_,rfl,_,r⟩ := f
    obtain ⟨U,i,g⟩ := ih r
    exact ⟨U,i.trans subset_union_right,g⟩
  | both _ _ a b =>
    rw [Form] at f
    obtain ⟨_,_,_,s,rfl,l,r⟩ := f
    obtain ⟨A,i,y⟩ := a l
    obtain ⟨B,j,z⟩ := b r
    exact ⟨_,union_subset_union i j,Form.joined (s.restrict i j y.nonempty z.nonempty) y z⟩
  | trans _ _ a b =>
    obtain ⟨U,i,g⟩ := b f
    obtain ⟨T,j,l⟩ := a g
    exact ⟨_,j.trans i,l⟩

lemma Split.cross (s : Split i L R) (l : x ∈ L) (h : y ∈ R)
    (a : Above j x y) : i ≤ j := by
  apply le_of_not_gt
  intro w
  have g := a i w
  rw [s.zero x l,s.one y h] at g
  contradiction

lemma Split.trace (s : Split i L R) :
    levels (L ∪ R) = insert i (levels L ∪ levels R) := by
  apply Subset.antisymm
  · intro j h
    apply mem_insert.mpr
    have b := s.maximal h
    obtain ⟨x,l,y,r,a,g⟩ := mem.mp h
    rcases mem_union.mp l with e|e <;> rcases mem_union.mp r with z|z
    · exact .inr (mem_union_left _ (mem.mpr ⟨_,e,_,z,a,g⟩))
    · exact .inl (le_antisymm b (s.cross e z a))
    · exact .inl (le_antisymm b (s.cross z e fun v w => (a v w).symm))
    exact .inr (mem_union_right _ (mem.mpr ⟨_,e,_,z,a,g⟩))
  exact insert_subset s.occurs (union_subset (levels_sub subset_union_left)
    (levels_sub subset_union_right))

lemma Form.single_levels (f : Form S tip) : levels S = ∅ := by
  rw [Form] at f
  obtain ⟨x,rfl⟩ := card_eq_one.mp f
  exact alone x

#print axioms Minor.realize
#print axioms Split.trace
end Bounds562.Step
