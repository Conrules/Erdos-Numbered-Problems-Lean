import ErdosGraph3.RootedLabels

/-!
# Removing a root and its assigned trees

Choose a root receiving at least one added vertex when
there is any. After removing that root and all its trees,
the strict inequality between the number of extra vertices
and the core size is preserved.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {k m n f a b d h r t N : ℕ} {e : V → W}

structure Tip (G : SimpleGraph V) (A B : Finset V) (x : V) (Q : Finset V) : Prop where
  mem : x ∈ A
  sub : Q ⊆ B
  small : #(B \ Q) < #(A.erase x)
  free : ∀ y ∈ A.erase x ∪ (B \ Q), ∀ z ∈ Q, ¬G.Adj y z

lemma Tip.rest (h : Tip G A B x Q) (g : Pattern G A B) :
    Pattern G (A.erase x) (B \ Q) :=
  ⟨(g.apart.mono_left (erase_subset _ _)).mono_right sdiff_subset,h.small,
    g.grows.mono (erase_subset _ _) sdiff_subset⟩

lemma Tip.join (h : Tip G A B x Q) :
    insert x (A.erase x ∪ (B \ Q) ∪ Q) = A ∪ B := by
  rw [union_assoc,sdiff_union_of_subset h.sub,←insert_union,insert_erase h.mem]

theorem Pattern.tip (g : Pattern G A B) (p : 2 ≤ #A) : ∃ x Q, Tip G A B x Q := by
  have a := card_pos.mp (show 0 < #A by omega)
  obtain ⟨u,h⟩ := g.grows.label g.apart a
  have v : ∃ x ∈ A, B.Nonempty → ∃ y ∈ B, u y = x := by
    rcases B.eq_empty_or_nonempty with t|⟨y,i⟩
    · obtain ⟨x,j⟩ := a
      exact ⟨x,j,by simp [t]⟩
    exact ⟨u y,h.maps _ (mem_union_right _ i),fun _ => ⟨y,i,rfl⟩⟩
  obtain ⟨x,i,b⟩ := v
  let Q := B.filter fun z => u z = x
  have r : Q ⊆ B := filter_subset _ _
  refine ⟨x,Q,i,r,?_,?_⟩
  · have d := card_sdiff_add_card_eq_card r
    have e := card_erase_add_one i
    have t := g.small
    rcases B.eq_empty_or_nonempty with z|z
    · rw [z,empty_sdiff,card_empty];omega
    obtain ⟨y,j,f⟩ := b z
    have l : 0 < #Q := card_pos.mpr ⟨y,mem_filter.mpr ⟨j,f⟩⟩
    omega
  intro y j z k e
  obtain ⟨l,w⟩ := mem_filter.mp k
  rcases mem_union.mp j with t|t
  · obtain ⟨t,d⟩ := mem_erase.mp t
    exact t ((h.root y d).symm.trans
      ((h.same z l y (mem_union_left _ d) e.symm).symm.trans w))
  obtain ⟨t,d⟩ := mem_sdiff.mp t
  exact d (mem_filter.mpr ⟨t,(h.same y t z (mem_union_right _ l) e).trans w⟩)

#print axioms Tip.rest
#print axioms Tip.join
#print axioms Pattern.tip
end Bounds545.Forest
