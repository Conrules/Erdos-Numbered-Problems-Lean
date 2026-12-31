import ErdosGraph3.ShadowPair

/-!
# The shadow has rainbow four-cycles

There is at most one covered cross-pair between different
edges of a link. In particular the completing vertex can
never be repeated on opposite edges of a four-cycle.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

lemma Pairs.block (t : Pairs H i x y u v) (h : BES H) (k : Linear H)
    (a : (graph H).Adj x u) (l : b = x ∨ b = y) : ¬(graph H).Adj b v := by
  intro d
  obtain ⟨w,p⟩ := a
  obtain ⟨z,q⟩ := d
  have r := h.wide t.left.mem t.right.mem p.mem q.mem (t.distinct k p q l)
  have s : (({i,x,y} : Finset V) ∪ {i,u,v}) ∪ ({x,u,w} ∪ {b,v,z}) ⊆
      {i,x,y,u,v,w,z} := by
    intro m hm
    simp only [mem_union,mem_insert,mem_singleton] at hm ⊢
    grind
  have g : #({i,x,y,u,v,w,z} : Finset V) ≤ 7 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ card_le_six)
  exact absurd (r.trans ((card_le_card s).trans g)) (by decide)

lemma consecutive (k : Linear H) (a : (graph H).Adj x y) (b : (graph H).Adj y z)
    (m : x ≠ z) : mate H x y ≠ mate H y z :=
  fun u => m (proper k a.symm b ((mate_symm k a).symm.trans u))

lemma opposite (h : BES H) (k : Linear H) (a : (graph H).Adj x y)
    (b : (graph H).Adj y z) (c : (graph H).Adj z w) (d : (graph H).Adj w x)
    (m : x ≠ z) : mate H x y ≠ mate H z w := by
  intro u
  have p := (covered a).turn.swap
  rw [u] at p
  have t := pairs k p (covered c).turn.swap m d.ne.symm
  exact t.flip.block h k d.symm (Or.inr rfl) b

theorem rainbow (h : BES H) (k : Linear H) : Rainbow (graph H) (mate H) := by
  refine ⟨fun _ _ => mate_symm k,?_⟩
  rintro x y z w ⟨⟨_,p,_,_,q,_⟩,a,b,c,d⟩
  exact ⟨consecutive k a b p,opposite h k a b c d p,(consecutive k d a q.symm).symm,
    consecutive k b c q,opposite h k b c d a q,consecutive k c d p.symm⟩

theorem latin (h : BES H) (k : Linear H) : Latin (graph H).Adj (mate H) :=
  (rainbow h k).latin (proper k)

#print axioms Pairs.block
#print axioms rainbow
#print axioms latin
end Bounds1178
