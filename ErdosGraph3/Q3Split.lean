import ErdosGraph3.Q3Grid

/-!
# A two-colour splitting with no four-cycle in either class

This is a direct ordered form of the reduction for bipartite C₆-free
graphs due to Győri. Mark each edge that is the upper-right corner of a
rectangle of edges. In every full rectangle the lower-left edge is unmarked,
since otherwise two disjoint middle edges give a six-cycle.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

variable {V : Type*} {A B : Finset V} {E F : V → V → Prop} {p q : V × V}

def NoFour (E : V → V → Prop) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ c ∈ A, ∀ b ∈ B, ∀ d ∈ B,
    a ≠ c → b ≠ d → E a b → E a d → E c b → E c d → False

lemma NoSix.sub (h : NoSix E A B) (sub : ∀ x y, F x y → E x y) : NoSix F A B := by
  have s (p : V × V) : through F A B p ⊆ through E A B p := by
    intro z hz
    obtain ⟨e,u,v,g,j⟩ := mem_through.mp hz
    obtain ⟨m,n,k⟩ := mem_grid.mp e
    exact mem_through.mpr ⟨mem_grid.mpr ⟨m,n,sub _ _ k⟩,u,v,sub _ _ g,sub _ _ j⟩
  exact fun p hp q hq r hr => h p hp q (s p hq) r (s p hr)

section Order
variable [LinearOrder V]

def marked (E : V → V → Prop) (A B : Finset V) (x y : V) : Prop :=
  ∃ q ∈ through E A B (x,y), q.1 < x ∧ q.2 < y

lemma ordered_four
    (h : ∀ a ∈ A, ∀ c ∈ A, ∀ b ∈ B, ∀ d ∈ B,
      a < c → b < d → F a b → F a d → F c b → F c d → False) : NoFour F A B := by
  intro a ha c hc b hb d hd ac bd ab ad cb cd
  rcases lt_or_gt_of_ne ac with le | ge <;> rcases lt_or_gt_of_ne bd with l | g
  · exact h a ha c hc b hb d hd le l ab ad cb cd
  · exact h a ha c hc d hd b hb le g ad ab cd cb
  · exact h c hc a ha b hb d hd ge l cb cd ab ad
  · exact h c hc a ha d hd b hb ge g cd cb ad ab

lemma NoSix.colors (h : NoSix E A B) (color : Prop) :
    NoFour (fun x y => E x y ∧ (marked E A B x y ↔ color)) A B := by
  apply ordered_four
  intro a ha c hc b hb d hd ac bd ab ad cb cd
  have high : marked E A B c d := by
    refine ⟨(a,b),mem_through.mpr ⟨mem_grid.mpr ⟨ha,hb,ab.1⟩,?_,?_,cb.1,ad.1⟩,ac,bd⟩
    · exact ac.ne'
    · exact bd.ne'
  have low := ab.2.mpr (cd.2.mp high)
  obtain ⟨q,hq,x,y⟩ := low
  have throughCD : (c,d) ∈ through E A B (a,b) :=
    mem_through.mpr ⟨mem_grid.mpr ⟨hc,hd,cd.1⟩,ac.ne,bd.ne,ad.1,cb.1⟩
  exact (h (a,b) (mem_product.mpr ⟨ha,hb⟩) q hq (c,d) throughCD).elim
    (x.trans ac).ne (y.trans bd).ne

end Order

theorem NoSix.half (h : NoSix E A B) :
    ∃ F : V → V → Prop, NoSix F A B ∧ NoFour F A B ∧ #(grid E A B) ≤ 2 * #(grid F A B) := by
  let _ := WellOrderingRel.isWellOrder (α := V)
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let C (u : Prop) (x y : V) := E x y ∧ (marked E A B x y ↔ u)
  have sub : grid E A B ⊆ grid (C True) A B ∪ grid (C False) A B := by
    intro p hp
    obtain ⟨a,b,e⟩ := mem_grid.mp hp
    by_cases m : marked E A B p.1 p.2
    · exact mem_union.mpr (.inl (mem_grid.mpr ⟨a,b,e,iff_true_intro m⟩))
    · exact mem_union.mpr (.inr (mem_grid.mpr ⟨a,b,e,iff_false_intro m⟩))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have good (u : Prop) : NoSix (C u) A B := h.sub (fun _ _ e => e.1)
  by_cases g : #(grid (C False) A B) ≤ #(grid (C True) A B)
  · exact ⟨_,good True,h.colors True,by omega⟩
  · exact ⟨_,good False,h.colors False,by omega⟩

#print axioms NoSix.half
end Bounds567.Cube
