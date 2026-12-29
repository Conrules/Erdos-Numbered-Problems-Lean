import ErdosGraph3.FourLayerDegree

/-!
# Avoiding every bipartite ten-edge pattern on seven vertices

The three rows would have degrees 4,3,3. The full row
and each other row have three common neighbors. Thus all
three sit in a single layer, contradicting their two
common neighbors. No restriction on K₃,₃ is needed.
-/

noncomputable section
namespace Bounds766.Layers
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {F V : Type*} [Field F] [Fintype F] [Fintype V] {L : Layout F}
  {G : SimpleGraph V} {B : Finset V} {a b c : V}

lemma lift_pair (f : G.Copy (graph L)) (h : 3 ≤ #(joint G a b)) :
    (f a).1 = (f b).1 := by
  have sub : (joint G a b).image f ⊆ joint (graph L) (f a) (f b) := by
    intro z hz
    obtain ⟨w,t,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_joint.mp t
    exact mem_joint.mpr ⟨f.toHom.map_rel' u,f.toHom.map_rel' v⟩
  apply heavy (L := L)
  have r := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective f from f.injective)] at r
  exact h.trans r

lemma full (r : Rows G B a b c) (cap : PairCap G 3)
    (e : 10 ≤ G.edgeSet.ncard) (h : 4 ≤ D G a) (f : G.Copy (graph L)) : False := by
  obtain ⟨four,t,_,⟨u,v,w⟩,ar⟩ := r
  have fa : ns G a = B := eq_of_subset_of_card_le u (four.le.trans h)
  have da : D G a = 4 := by rw [D,fa,four]
  have ab := bounds_pair u v
  have ac := bounds_pair u w
  have bc := bounds_pair v w
  have s := cap t.1
  have r := cap t.2.1
  have l := lift_pair (a := a) (b := b) f (by omega)
  have m := lift_pair (a := a) (b := c) f (by omega)
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp (show 1 < #(joint G b c) by omega)
  have links (z : V) (hz : z ∈ joint G b c) :
      Link L (f a) (f z) ∧ Link L (f b) (f z) ∧ Link L (f c) (f z) := by
    have az : G.Adj a z := mem_ns.mp (fa.symm ▸ v (mem_inter.mp hz).1)
    exact ⟨(f.toHom.map_rel' az).2,(f.toHom.map_rel' (mem_joint.mp hz).1).2,
      (f.toHom.map_rel' (mem_joint.mp hz).2).2⟩
  obtain ⟨i,j,k⟩ := links x hx
  obtain ⟨p,q,d⟩ := links y hy
  exact f.injective.ne xy (triple_unique (f.injective.ne t.1) (f.injective.ne t.2.1)
    (f.injective.ne t.2.2) l m i j k p q d)

theorem ten_free (L : Layout F) (sz : Fintype.card V = 7)
    (p : G.IsBipartite) (e : 10 ≤ G.edgeSet.ncard) : G.Free (graph L) := by
  intro copy
  have cap := CosetGraph.pair_of_copy (pair_bound L) copy
  obtain ⟨B,a,b,c,r⟩ := rows_of_seven sz cap p (by omega)
  obtain ⟨f⟩ := copy
  by_cases t : 4 ≤ D G a
  · exact full r cap e t f
  obtain ⟨q,⟨ab,ac,bc⟩,⟨na,nb,nc⟩,⟨u,v,w⟩,s⟩ := r
  by_cases h : 4 ≤ D G b
  · exact full (a := b) (b := a) (c := c) (B := B)
      ⟨q,⟨ab.symm,bc,ac⟩,⟨nb,na,nc⟩,⟨v,u,w⟩,by omega⟩ cap e h f
  exact full (a := c) (b := a) (c := b) (B := B)
    ⟨q,⟨ac.symm,bc.symm,ab⟩,⟨nc,na,nb⟩,⟨w,u,v⟩,by omega⟩ cap e (by omega) f

#print axioms full
#print axioms ten_free
end Bounds766.Layers
