import ErdosGraph3.TriangleInterfaceRim

/-!
# The matching condition allows at most three old edges

If three of five labels are independent, each has at most
one neighbour. If the other two are adjacent neither can
have a neighbour in that triple. Otherwise count crossing
edges from the two sides.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {R : V → V → Prop}
  {D A I J B : Finset V} {x y z a b c u v : V}

lemma cross_only (l : Gᶜ.IsClique (I : Set V)) (i : x ∈ I) (D : Finset V) :
    near G D x = near G (D \ I) x := by
  ext y
  rw [mem_near,mem_near]
  exact ⟨fun t => ⟨mem_sdiff.mpr ⟨t.1,fun a => (l i a t.2.ne).2 t.2⟩,t.2⟩,
    fun t => ⟨(mem_sdiff.mp t.1).1,t.2⟩⟩

lemma Paired.first (p : Paired G D) (a : I ⊆ D) (c : Gᶜ.IsClique (I : Set V))
    (t : #I = 3) : ∑ x ∈ I, #(near G D x) ≤ 3 := by
  calc
    _ ≤ ∑ _ ∈ I, 1 := by
      refine sum_le_sum fun x i => ?_
      rw [cross_only c i]
      apply le_trans _ ((p.remove a c t i).le (mem_insert_self _ _))
      exact card_le_card (fun _ j => mem_near.mpr
        ⟨mem_insert_of_mem (mem_near.mp j).1,(mem_near.mp j).2⟩)
    _ = _ := by simp [t]

lemma count_both (G : SimpleGraph V) (I J : Finset V) :
    ∑ x ∈ I, #(near G J x) = ∑ y ∈ J, #(near G I y) := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    G.Adj (s := I) (t := J)
  simp only [bipartiteAbove,bipartiteBelow] at e
  refine Eq.trans ?_ (e.trans ?_)
  · exact sum_congr rfl fun x _ => congrArg Finset.card (by ext z;rw [mem_near,mem_filter])
  refine sum_congr rfl fun y _ => congrArg Finset.card ?_
  ext z
  rw [mem_filter,mem_near,adj_comm]

lemma Paired.last (p : Paired G D) (a : I ⊆ D) (c : Gᶜ.IsClique (I : Set V))
    (t : #I = 3) (m : #D = 5) :
    ∑ x ∈ D \ I, #(near G D x) ≤ 3 := by
  let J := D \ I
  have b : #J = 2 := by
    have g := card_sdiff_add_card_eq_card a
    unfold J
    omega
  by_cases w : Gᶜ.IsClique (J : Set V)
  · have z : D \ J = I := Finset.sdiff_sdiff_eq_self a
    rw [sum_congr rfl (fun x i => congrArg Finset.card (cross_only w i D)),z,count_both]
    have e := p.first a c t
    rw [sum_congr rfl (fun x i => congrArg Finset.card (cross_only c i D))] at e
    exact e
  obtain ⟨v,r,h,j⟩ := card_eq_two.mp b
  have l : G.Adj v r := by
    rw [j] at w
    by_contra g
    exact w (by
      simp only [coe_insert,coe_singleton,SimpleGraph.isClique_pair]
      exact fun _ => ⟨h,g⟩)
  have f (x) (i : x ∈ J) : #(near G D x) ≤ 1 := by
    have y : near G D x ⊆ J.erase x := by
      intro u k
      obtain ⟨d,z⟩ := mem_near.mp k
      refine mem_erase.mpr ⟨z.ne.symm,mem_sdiff.mpr ⟨d,fun g => ?_⟩⟩
      have o : u ∉ J := fun w => (mem_sdiff.mp w).2 g
      have u₁ : v ∈ J := j.symm ▸ mem_insert_self _ _
      have u₂ : r ∈ J := j.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      exact (p.remove a c t g).avoid (by rw [card_insert_of_notMem o,b])
        (mem_insert_self _ _) (mem_insert_of_mem u₁) (mem_insert_of_mem u₂)
        l (fun t => o (t.symm ▸ u₁)) (fun t => o (t.symm ▸ u₂))
        (mem_insert_of_mem i) z.symm
    exact (card_le_card y).trans (by rw [card_erase_of_mem i,b])
  exact (sum_le_sum f).trans (by simp [b])

#print axioms cross_only
#print axioms Paired.first
#print axioms count_both
#print axioms Paired.last
end Bounds544.Interface
