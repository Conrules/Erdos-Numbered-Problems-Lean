import ErdosGraph3.SevenCosetPadding

/-!
# Ten-edge patterns in a graph with the completion law

A bipartite candidate avoiding K₃,₃ must have one full row.
The other rows cover four columns with two columns shared.
The host would then join both these rows to all four columns,
violating its pair bound. We only complete edges in the host.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open Bounds766.Brown

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {J : SimpleGraph W}
  {A B S T : Finset V} {a b c d u v w x y z : V} {n k l m : ℕ}

lemma full_obstruction (r : Rows G B a b c) (cap : PairCap J 3) (cl : Closed J)
    (n : No33 G) (e : 10 ≤ G.edgeSet.ncard) (h : 4 ≤ D G a)
    (f : G.Copy J) : False := by
  obtain ⟨four,t,⟨_,nb,_⟩,⟨u,v,w⟩,ar⟩ := r
  have fa : ns G a = B := eq_of_subset_of_card_le u (four.le.trans h)
  have da : D G a = 4 := by rw [D,fa,four]
  have total : 6 ≤ D G b+D G c := by omega
  have p : 1 < #(joint G b c) := by
    have i := bounds_pair v w
    omega
  have j : #(joint G b c) ≤ 2 := by
    refine (card_le_card ?_).trans (n t)
    exact fun y hy => mem_triple.mpr ⟨mem_ns.mp (fa.symm ▸ v (mem_inter.mp hy).1),
      (mem_joint.mp hy).1,(mem_joint.mp hy).2⟩
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp p
  have cov : 4 ≤ #(ns G b ∪ ns G c) := by
    have s := card_union_add_card_inter (ns G b) (ns G c)
    unfold D at total
    unfold joint at j
    omega
  have g (z : V) (hz : z ∈ B) : J.Adj (f a) (f z) :=
    f.toHom.map_rel' (mem_ns.mp (fa.symm ▸ hz))
  have sub : (ns G b ∪ ns G c).image f ⊆ joint J (f a) (f b) := by
    intro i hi
    obtain ⟨z,z₁,rfl⟩ := mem_image.mp hi
    have zB := union_subset v w z₁
    refine mem_joint.mpr ⟨g z zB,?_⟩
    rcases mem_union.mp z₁ with hb|hc
    · exact f.toHom.map_rel' (mem_ns.mp hb)
    have acb : Apart (f a) (f c) (f b) :=
      ⟨f.injective.ne t.2.1,f.injective.ne t.1,f.injective.ne t.2.2.symm⟩
    exact cl acb (f.injective.ne xy) (f.injective.ne (ne_of_mem_of_not_mem zB nb).symm)
      (g x (v (mem_inter.mp hx).1)) (f.toHom.map_rel' (mem_joint.mp hx).2)
      (f.toHom.map_rel' (mem_joint.mp hx).1)
      (g y (v (mem_inter.mp hy).1)) (f.toHom.map_rel' (mem_joint.mp hy).2)
      (f.toHom.map_rel' (mem_joint.mp hy).1) (g z zB) (f.toHom.map_rel' (mem_ns.mp hc))
  have b := (card_le_card sub).trans (cap (f.injective.ne t.1))
  rw [card_image_of_injective _ (show Function.Injective f from f.injective)] at b
  omega

theorem ten_obstruction (sz : Fintype.card V = 7) (p : G.IsBipartite)
    (n : No33 G) (e : 10 ≤ G.edgeSet.ncard) (cap : PairCap J 3) (cl : Closed J) :
    ¬ G ⊑ J := by
  intro copy
  obtain ⟨B,a,b,c,r⟩ := rows_of_seven sz (pair_of_copy cap copy) p (by omega)
  obtain ⟨f⟩ := copy
  by_cases t : 4 ≤ D G a
  · exact full_obstruction r cap cl n e t f
  obtain ⟨q,⟨ab,ac,bc⟩,⟨na,nb,nc⟩,⟨u,v,w⟩,s⟩ := r
  by_cases h : 4 ≤ D G b
  · exact full_obstruction (a := b) (b := a) (c := c) (B := B)
      ⟨q,⟨ab.symm,bc,ac⟩,⟨nb,na,nc⟩,⟨v,u,w⟩,by omega⟩ cap cl n e h f
  exact full_obstruction (a := c) (b := a) (c := b) (B := B)
    ⟨q,⟨ac.symm,bc.symm,ab⟩,⟨nc,na,nb⟩,⟨w,u,v⟩,by omega⟩ cap cl n e (by omega) f

#print axioms full_obstruction
#print axioms ten_obstruction
end Bounds766.CosetGraph
