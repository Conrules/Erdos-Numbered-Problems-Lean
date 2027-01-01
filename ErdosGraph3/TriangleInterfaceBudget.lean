import ErdosGraph3.TriangleInterfaceFour

/-!
# Two disjoint legal contacts

Count all unused vertices as well as the doubled labels
inside two disjoint legal contacts. The legal neighbourhoods
cover all but a clique and each has size at most its old
size plus one.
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

lemma Rule.cost (a : A ⊆ doubles F X) (b : B ⊆ doubles F X)
    (i : Legal G X A) (j : Legal G X B) (t : Disjoint A B) :
    #A + #B + #(free F X Y) ≤ 4 := by
  let D := A ∪ B
  let P := D.biUnion (cell F)
  let U := free F X Y
  let T := (P ∪ U) \ (F A ∪ F B)
  have e := union_subset a b
  have l : D ⊆ X := fun _ u => original (e u)
  have q : Disjoint P U := disjoint_left.mpr fun v m u => by
    obtain ⟨x,r,s⟩ := mem_biUnion.mp m
    exact (mem_sdiff.mp u).2 (mem_biUnion.mpr ⟨x,l r,s⟩)
  have w : #T ≤ 2 := by
    refine h.empty (sdiff_subset.trans (union_subset (h.all l) sdiff_subset)) ?_
    intro x k c
    obtain ⟨y,g,f⟩ := c _ (one _ k) (mem_singleton_self _)
    have z : y ∈ P := (mem_union.mp (mem_sdiff.mp f).1).resolve_right
      fun y' => (mem_sdiff.mp y').2 (mem_biUnion.mpr ⟨x,k,g⟩)
    obtain ⟨r,v,s⟩ := mem_biUnion.mp z
    have u : x ∈ D := (h.identify k (l v) g s).symm ▸ v
    rcases mem_union.mp u with p|p
    · obtain ⟨y,g,f⟩ := c _ i p
      exact ((mem_sdiff.mp f).2 (mem_union_left _ g)).elim
    obtain ⟨y,g,f⟩ := c _ j p
    exact ((mem_sdiff.mp f).2 (mem_union_right _ g)).elim
  have v := card_sdiff_add_card_inter (P ∪ U) (F A ∪ F B)
  have r := (card_le_card (inter_subset_right : (P ∪ U) ∩ (F A ∪ F B) ⊆ _)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (h.legal_size i) (h.legal_size j)))
  rw [card_union_of_disjoint q] at v
  have p : #P = (#A+#B)*2 := (h.packed e).trans (by rw [card_union_of_disjoint t])
  change #A + #B + #U ≤ 4
  unfold T at w
  omega

#print axioms Rule.cost
end Bounds544.Interface
