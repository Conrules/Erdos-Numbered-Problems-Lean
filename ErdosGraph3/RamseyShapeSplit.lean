import ErdosGraph3.RamseyShapeTree

/-!
# The top split of a nontrivial set of binary words

At the largest coordinate which varies, the value of the bit
partitions a set into two nonempty sides. The same split applies
to every subset meeting both sides.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L R A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

structure Split (i : Fin n) (L R : Finset (Word n)) : Prop where
  left : L.Nonempty
  right : R.Nonempty
  zero : ∀ x ∈ L, x i = false
  one : ∀ y ∈ R, y i = true
  top : ∀ x ∈ L ∪ R, ∀ y ∈ L ∪ R, Above i x y

lemma Split.disjoint (s : Split i L R) : Disjoint L R := by
  refine disjoint_left.mpr ?_
  intro x l h
  have := (s.zero x l).symm.trans (s.one x h)
  contradiction

lemma Split.small (s : Split i L R) : #L < #(L ∪ R) ∧ #R < #(L ∪ R) := by
  rw [card_union_of_disjoint s.disjoint]
  have := card_pos.mpr s.left
  have := card_pos.mpr s.right
  omega

lemma Split.restrict (s : Split i L R) (a : A ⊆ L) (b : B ⊆ R)
    (l : A.Nonempty) (h : B.Nonempty) : Split i A B := by
  have w := union_subset_union a b
  exact ⟨l,h,fun x u => s.zero x (a u),fun y v => s.one y (b v),
    fun x u y v => s.top x (w u) y (w v)⟩

lemma split (p : 2 ≤ #S) : ∃ i L R, Split i L R ∧ S = L ∪ R := by
  obtain ⟨x,h,y,l,w⟩ := one_lt_card.mp p
  obtain ⟨i,g⟩ := Function.ne_iff.mp w
  let D := univ.filter (fun i : Fin n => ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i)
  have v : D.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,x,h,y,l,g⟩⟩
  let j := D.max' v
  let L := S.filter (fun x => x j = false)
  let R := S.filter (fun x => x j = true)
  have t : S = L ∪ R := by
    ext x
    cases e : x j <;> simp [L,R,e]
  obtain ⟨a,u,b,z,e⟩ := (mem_filter.mp (max'_mem D v)).2
  change a j ≠ b j at e
  have m : L.Nonempty ∧ R.Nonempty := by
    cases f : a j <;> cases q : b j <;> simp [f,q] at e
    · exact ⟨⟨a,mem_filter.mpr ⟨u,f⟩⟩,⟨b,mem_filter.mpr ⟨z,q⟩⟩⟩
    exact ⟨⟨b,mem_filter.mpr ⟨z,q⟩⟩,⟨a,mem_filter.mpr ⟨u,f⟩⟩⟩
  refine ⟨j,L,R,⟨m.1,m.2,fun _ r => (mem_filter.mp r).2,
    fun _ r => (mem_filter.mp r).2,?_⟩,t⟩
  rw [←t]
  intro x r y o i a'
  by_contra q
  exact a'.not_ge (le_max' D i (mem_filter.mpr ⟨mem_univ _,x,r,y,o,q⟩))

#print axioms split
#print axioms Split.restrict
end Bounds562.Step
