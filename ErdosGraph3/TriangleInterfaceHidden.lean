import ErdosGraph3.TriangleInterfaceCount

/-!
# A vertex missed by an outside contact

Two doubled labels that are not adjacent contribute four
points. A common contact can see at most three. One omitted
point can be added to any disjoint set of labels without
adding a recoverable label.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

structure Hidden (G : SimpleGraph V) (X : Finset V) (F : Finset V → Finset W)
    (B : Finset V) (w : W) : Prop where
  legal : Legal G X B
  label : ∀ ⦃x⦄, x ∈ X → w ∈ cell F x → x ∈ B
  missed : w ∉ F B

variable (h : Rule G X H Y F)
include h

lemma Rule.of_free (p : w ∈ free F X Y) : Hidden G X F ∅ w := by
  have i : Legal G X ∅ := ⟨empty_subset _,by simp,by simp⟩
  refine ⟨i,fun x j k => ((mem_sdiff.mp p).2 (mem_biUnion.mpr ⟨x,j,k⟩)).elim,
    fun b => disjoint_left.mp (h.separate i i (by simp)) b b⟩

lemma Rule.of_missing (p : Legal G X B) (q : w ∈ B.biUnion (cell F)) (r : w ∉ F B) :
    Hidden G X F B w := by
  obtain ⟨y,i,j⟩ := mem_biUnion.mp q
  refine ⟨p,fun x k l => ?_,r⟩
  rwa [h.identify k (p.sub i) l j]

theorem Rule.hidden_pair (p : x ∈ doubles F X) (q : y ∈ doubles F X)
    (u : x ≠ y) (b : ¬G.Adj x y) :
    ∃ w ∈ Y, Hidden G X F {x,y} w := by
  have a : ({x,y} : Finset V) ⊆ doubles F X :=
    insert_subset p (singleton_subset_iff.mpr q)
  have s := two (original p) (original q) b
  have v := h.packed a
  rw [card_pair u] at v
  have z := h.pair_limit (original p) (original q) b
  obtain ⟨w,i,j⟩ := not_subset.mp (show ¬({x,y} : Finset V).biUnion (cell F) ⊆ F {x,y}
    from fun t => by have := card_le_card t;omega)
  exact ⟨w,h.all s.sub i,h.of_missing s i j⟩

theorem Rule.hidden_add (t : Hidden G X F B w) (a : A ⊆ X) (u : Disjoint B A) :
    Confined G X F (insert w (A.biUnion (cell F))) A := by
  intro x i c
  obtain ⟨v,p,j⟩ := c _ (one _ i) (mem_singleton_self _)
  rcases mem_insert.mp j with rfl | j
  · obtain ⟨s,b,d⟩ := c _ t.legal (t.label i p)
    rcases mem_insert.mp d with rfl|d
    · exact (t.missed b).elim
    obtain ⟨y,l,k⟩ := mem_biUnion.mp d
    exact (disjoint_left.mp u (h.cell_sep (a l) t.legal k b) l).elim
  obtain ⟨y,l,k⟩ := mem_biUnion.mp j
  rwa [h.identify i (a l) p k]

#print axioms Rule.of_free
#print axioms Rule.of_missing
#print axioms Rule.hidden_pair
#print axioms Rule.hidden_add
end Bounds544.Interface
