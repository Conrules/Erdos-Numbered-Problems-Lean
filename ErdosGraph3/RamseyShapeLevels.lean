import ErdosGraph3.RamseyShapeSplit

/-!
# Splitting levels and uniqueness

The level set consists of coordinates attained as the highest
difference of some pair. Distinct subtrees may use the same
coordinates, but the top point of a split is fresh on both sides.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L R A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

def levels (S : Finset (Word n)) :=
  univ.filter (fun i : Fin n => ∃ x ∈ S, ∃ y ∈ S, Above i x y ∧ x i ≠ y i)

lemma mem : i ∈ levels S ↔ ∃ x ∈ S, ∃ y ∈ S, Above i x y ∧ x i ≠ y i := by
  simp [levels]

lemma levels_sub (u : U ⊆ T) : levels U ⊆ levels T := by
  intro j i
  obtain ⟨x,l,y,h,e⟩ := mem.mp i
  exact mem.mpr ⟨x,u l,y,u h,e⟩

lemma alone (x : Word n) : levels {x} = ∅ := by
  ext i
  simp [mem]

lemma Split.occurs (s : Split i L R) : i ∈ levels (L ∪ R) := by
  obtain ⟨x,l⟩ := s.left
  obtain ⟨y,h⟩ := s.right
  have a := mem_union_left R l
  have b := mem_union_right L h
  exact mem.mpr ⟨x,a,y,b,s.top x a y b,by rw [s.zero x l,s.one y h]; decide⟩

lemma Split.maximal (s : Split i L R) (a : j ∈ levels (L ∪ R)) : j ≤ i := by
  obtain ⟨x,l,y,h,_,e⟩ := mem.mp a
  exact le_of_not_gt fun g => e (s.top x l y h j g)

lemma Split.fresh (s : Split i L R) : i ∉ levels L ∧ i ∉ levels R := by
  constructor
  · intro l
    obtain ⟨x,h,y,g,_,e⟩ := mem.mp l
    exact e ((s.zero _ h).trans (s.zero _ g).symm)
  intro l
  obtain ⟨x,h,y,g,_,e⟩ := mem.mp l
  exact e ((s.one _ h).trans (s.one _ g).symm)

lemma Split.partition (s : Split i L R) :
    (L ∪ R).filter (fun x => x i = false) = L ∧
    (L ∪ R).filter (fun x => x i = true) = R := by
  constructor
  · ext x
    refine ⟨fun a => ?_,fun l => mem_filter.mpr ⟨mem_union_left _ l,s.zero _ l⟩⟩
    obtain ⟨b,c⟩ := mem_filter.mp a
    exact (mem_union.mp b).resolve_right fun h => by rw [s.one x h] at c; contradiction
  ext x
  refine ⟨fun a => ?_,fun h => mem_filter.mpr ⟨mem_union_right _ h,s.one _ h⟩⟩
  obtain ⟨b,c⟩ := mem_filter.mp a
  exact (mem_union.mp b).resolve_left fun l => by rw [s.zero x l] at c; contradiction

theorem Split.unique (s : Split i L R) (z : Split j A B) (d : L ∪ R = A ∪ B) :
    i = j ∧ L = A ∧ R = B := by
  have e := le_antisymm (z.maximal (d ▸ s.occurs)) (s.maximal (d.symm ▸ z.occurs))
  subst j
  have g := s.partition
  rw [d] at g
  exact ⟨rfl,g.1.symm.trans z.partition.1,g.2.symm.trans z.partition.2⟩

#print axioms Split.fresh
#print axioms Split.unique
end Bounds562.Step
