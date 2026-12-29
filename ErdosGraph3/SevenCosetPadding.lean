import ErdosGraph3.SevenCosetClosure
import ErdosGraph3.SevenBrownGap

/-!
# Passing to an order larger than the quotient graph

Adding isolates preserves both restrictions on the host. The
completion law is used in the host itself. Only the upper
codegree bound passes down to an arbitrary subgraph.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open Bounds766.Brown

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {J : SimpleGraph W}
  {A B S T : Finset V} {a b c d u v w x y z : V} {n k l m : ℕ}

lemma pair_of_copy (p : PairCap J m) (h : G ⊑ J) : PairCap G m := by
  obtain ⟨f⟩ := h
  intro a b ab
  have sub : (joint G a b).image f ⊆ joint J (f a) (f b) := by
    intro z hz
    obtain ⟨w,t,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_joint.mp t
    exact mem_joint.mpr ⟨f.toHom.map_rel' u,f.toHom.map_rel' v⟩
  have r := (card_le_card sub).trans (p (f.injective.ne ab))
  rwa [card_image_of_injective _ (show Function.Injective f from f.injective)] at r

lemma pair_push (p : PairCap G m) (i : V ↪ W) : PairCap (G.map i) m := by
  intro x y ne
  rcases (joint (G.map i) x y).eq_empty_or_nonempty with e|⟨z,t⟩
  · simp [e]
  obtain ⟨q,r⟩ := mem_joint.mp t
  obtain ⟨a,_,_,rfl,_⟩ := (map_adj i G _ _).mp q
  obtain ⟨b,_,_,rfl,_⟩ := (map_adj i G _ _).mp r
  have sub : joint (G.map i) (i a) (i b) ⊆ (joint G a b).image i := by
    intro w hw
    obtain ⟨wa,wb⟩ := mem_joint.mp hw
    obtain ⟨u,t,ut,ua,rfl⟩ := (map_adj i G _ _).mp wa
    rw [i.injective ua] at ut
    exact mem_image.mpr ⟨t,mem_joint.mpr ⟨ut,map_adj_apply.mp wb⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (p (fun e => ne (congrArg i e))))

omit [Fintype V] [Fintype W] in
lemma Closed.push (p : Closed G) (i : V ↪ W) : Closed (G.map i) := by
  intro a b c x y z t xy cz ax bx cx ay' by' cy az bz
  obtain ⟨a,x,_,rfl,rfl⟩ := (map_adj i G _ _).mp ax
  obtain ⟨b,_,_,rfl,_⟩ := (map_adj i G _ _).mp bx
  obtain ⟨c,_,_,rfl,_⟩ := (map_adj i G _ _).mp cx
  obtain ⟨_,y,_,_,rfl⟩ := (map_adj i G _ _).mp ay'
  obtain ⟨_,z,_,_,rfl⟩ := (map_adj i G _ _).mp az
  simp only [map_adj_apply] at ax bx cx ay' by' cy az bz ⊢
  exact p ⟨fun h => t.1 (congrArg i h),fun h => t.2.1 (congrArg i h),
    fun h => t.2.2 (congrArg i h)⟩ (fun h => xy (congrArg i h))
    (fun h => cz (congrArg i h)) ax bx cx ay' by' cy az bz

theorem padded (p : PairCap G 3) (c : Closed G) (v : Fintype.card V ≤ n) :
    ∃ L : SimpleGraph (Fin n), PairCap L 3 ∧ Closed L ∧ L.edgeSet.ncard = G.edgeSet.ncard := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin n) by simpa using v)
  exact ⟨G.map i,pair_push p i,c.push i,by
    rw [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective]⟩

#print axioms pair_of_copy
#print axioms pair_push
#print axioms Closed.push
#print axioms padded
end Bounds766.CosetGraph
