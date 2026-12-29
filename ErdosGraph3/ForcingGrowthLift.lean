import ErdosGraph3.ForcingGrowthCaps

/-!
# Bipartite hosts for the variable forcing problem

The bipartite double cover doubles both cardinalities. Projection
is injective on each neighbourhood, which preserves both the
pair and triple restrictions. Add isolates to reach any larger
host order.
-/

noncomputable section
namespace Bounds766.Growth
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {A B : Finset V} {n k m l p t : ℕ}

def project : V ⊕ V → V := Sum.elim id id

omit [Fintype V] in
lemma project_adj {x y : V ⊕ V} (h : G.bipartiteDoubleCover.Adj x y) :
    G.Adj (project x) (project y) := by
  cases x <;> cases y <;> simp_all [project]

omit [Fintype V] in
lemma project_ne {x y z : V ⊕ V} (p : G.bipartiteDoubleCover.Adj z x)
    (r : G.bipartiteDoubleCover.Adj z y) (ne : x ≠ y) : project x ≠ project y := by
  cases x <;> cases y <;> cases z <;> simp_all [project]

theorem lift_pair (s : PairCap G t) : PairCap G.bipartiteDoubleCover t := by
  let J := G.bipartiteDoubleCover
  intro x y xy
  rcases (joint J x y).eq_empty_or_nonempty with e|⟨z,v⟩
  · rw [show joint G.bipartiteDoubleCover x y = ∅ from e]
    simp
  obtain ⟨p,q⟩ := mem_joint.mp v
  have ne := project_ne p.symm q.symm xy
  have u : (joint J x y).image project ⊆ joint G (project x) (project y) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have b := mem_joint.mp hb
    exact mem_joint.mpr ⟨project_adj b.1,project_adj b.2⟩
  have inj : Set.InjOn (project (V := V)) (↑(joint J x y) : Set (V ⊕ V)) := by
    intro a ha b hb e
    by_contra h
    exact project_ne (mem_joint.mp ha).1 (mem_joint.mp hb).1 h e
  have l := (card_le_card u).trans (s ne)
  rwa [card_image_iff.mpr inj] at l

theorem lift_triple (s : No33 G) : No33 G.bipartiteDoubleCover := by
  let J := G.bipartiteDoubleCover
  intro a b c abc
  rcases (triple J a b c).eq_empty_or_nonempty with e|⟨z,v⟩
  · rw [show triple G.bipartiteDoubleCover a b c = ∅ from e]
    simp
  obtain ⟨p,q,r⟩ := mem_triple.mp v
  have apart : Apart (project a) (project b) (project c) :=
    ⟨project_ne p.symm q.symm abc.1,project_ne p.symm r.symm abc.2.1,
      project_ne q.symm r.symm abc.2.2⟩
  have u : (triple J a b c).image project ⊆ triple G (project a) (project b) (project c) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨e,f,g⟩ := mem_triple.mp hy
    exact mem_triple.mpr ⟨project_adj e,project_adj f,project_adj g⟩
  have inj : Set.InjOn (project (V := V)) (↑(triple J a b c) : Set (V ⊕ V)) := by
    intro x hx y hy e
    by_contra h
    exact project_ne (mem_triple.mp hx).1 (mem_triple.mp hy).1 h e
  have l := (card_le_card u).trans (s apart)
  rwa [card_image_iff.mpr inj] at l

lemma lift_size (G : SimpleGraph V) :
    G.bipartiteDoubleCover.edgeSet.ncard = 2*G.edgeSet.ncard := by
  have t := card_edgeFinset_bipartiteDoubleCover (G := G)
  rwa [← Set.ncard_coe_finset,coe_edgeFinset,← Set.ncard_coe_finset,coe_edgeFinset] at t

omit [Fintype V] [Fintype W] in
lemma copy_bipartite (p : G.IsBipartite) (h : H ⊑ G) : H.IsBipartite := by
  obtain ⟨f⟩ := h
  exact Colorable.of_hom f.toHom p

theorem double_host {P : SimpleGraph (Fin n) → Prop}
    (G : SimpleGraph V) (v : 2*Fintype.card V ≤ n)
    (u : ∀ i : V ⊕ V ↪ Fin n, P (G.bipartiteDoubleCover.map i)) :
    ∃ J : SimpleGraph (Fin n), J.IsBipartite ∧ P J ∧ J.edgeSet.ncard = 2*G.edgeSet.ncard := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (V ⊕ V) ≤ Fintype.card (Fin n) by
      rw [Fintype.card_sum,Fintype.card_fin,← two_mul]
      exact v)
  exact ⟨_,Colorable.map i (isBipartite_bipartiteDoubleCover (G := G)),u i,by
    rw [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective,lift_size]⟩

#print axioms lift_pair
#print axioms lift_triple
#print axioms lift_size
#print axioms double_host
end Bounds766.Growth
