import ErdosGraph3.RamseyLevelHost

/-!
# The only exceptional order pattern in the host

A large edge omitting either point of the right child is a
one-direction caterpillar on levels in D. Otherwise it has
the whole right pair, branching below every split of its
left caterpillar. In particular all splitting coordinates of
the latter pattern are distinct.
-/

noncomputable section
namespace Bounds562.Step.Pattern
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r d : ℕ} {i j : Fin n} {x y w : Word n}
  {A B S T U V : Finset (Word n)} {D E J : Finset (Fin n)}
  {p q t u v : Shape} {b : Bool}
  {g : Finset (Word n) → Bool} {c : Finset (Fin n) → Bool}

def RightPair (j : Fin n) (r : ℕ) (S : Finset (Word n)) :=
  ∃ i A B, Split i A B ∧ S = A ∪ B ∧ Form A (back (r-2)) ∧
    #B = 2 ∧ levels B = {j} ∧ j < i ∧ AboveIndex j (levels A)

lemma Host.size (h : Host i j D A B) (a : #D + 1 = k) :
    #(A ∪ B) = k+1 := by
  have := card_pos.mpr (show D.Nonempty from ⟨i,h.atTop⟩)
  rw [card_union_of_disjoint h.root.disjoint,h.tree.size,(back_size _).1,h.two]
  omega

theorem Host.edges (h : Host i j D A B) (p : 3 ≤ r)
    (l : S ⊆ A ∪ B) (m : #S = r+1) :
    (Form S (back r) ∧ levels S ⊆ D) ∨ RightPair j r S := by
  have e : S = S ∩ A ∪ S ∩ B := by rw [←inter_union_distrib_left,inter_eq_left.mpr l]
  have d : Disjoint (S ∩ A) (S ∩ B) :=
    h.root.disjoint.mono inter_subset_right inter_subset_right
  have a := card_union_of_disjoint d
  rw [←e,m] at a
  have b : #(S ∩ B) ≤ 2 := (card_le_card inter_subset_right).trans_eq h.two
  have x := card_pos.mp (by omega : 0 < #(S ∩ A))
  obtain ⟨u,f⟩ := sub_back h.tree inter_subset_right x
  have y := f.size.trans (back_size _).1
  have w := (levels_sub (show S ∩ A ⊆ A from inter_subset_right)).trans h.support
  by_cases o : (S ∩ B).Nonempty
  · have s := h.root.restrict inter_subset_right inter_subset_right x o
    have := card_pos.mpr o
    by_cases t : #(S ∩ B) = 1
    · have z : Form (S ∩ B) tip := by rwa [Form]
      left
      rw [e,show r = u+1 by omega,back]
      refine ⟨Form.joined s f z,?_⟩
      rw [s.trace,z.single_levels,union_empty]
      exact insert_subset h.atTop w
    have v : S ∩ B = B := eq_of_subset_of_card_le inter_subset_right
      (by rw [h.two]; omega)
    rw [v] at s e
    exact .inr ⟨i,_,_,s,e,by rwa [show r-2 = u by omega],h.two,h.bottom,
      h.above _ h.atTop,fun r q => h.above r (w q)⟩
  rw [not_nonempty_iff_eq_empty.mp o,union_empty] at e
  rw [not_nonempty_iff_eq_empty.mp o,card_empty] at a
  left
  rw [e,show r = u by omega]
  exact ⟨f,w⟩

#print axioms Host.size
#print axioms Host.edges
end Bounds562.Step.Pattern
