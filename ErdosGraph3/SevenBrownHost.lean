import ErdosGraph3.SevenBrownSize

/-!
# Isolated padding of the quadratic construction

The triple codegree condition is stable under adding isolates.
A graph on exactly n vertices is convenient for comparison
with extremalNumber in the fixed-pattern formulation.
-/

noncomputable section
namespace Bounds766.Brown
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {A B : Finset V} {a b c : V} {n k m p l : ℕ}

lemma No33.push (s : No33 G) (i : V ↪ W) : No33 (G.map i) := by
  intro x y z h
  rcases (triple (G.map i) x y z).eq_empty_or_nonempty with e|⟨u,r⟩
  · simp [e]
  obtain ⟨p,q,t⟩ := mem_triple.mp r
  obtain ⟨a,_,_,rfl,_⟩ := (map_adj i G _ _).mp p
  obtain ⟨b,_,_,rfl,_⟩ := (map_adj i G _ _).mp q
  obtain ⟨c,_,_,rfl,_⟩ := (map_adj i G _ _).mp t
  have abc : Apart a b c :=
    ⟨fun e => h.1 (congrArg i e), fun e => h.2.1 (congrArg i e),
      fun e => h.2.2 (congrArg i e)⟩
  have sub : triple (G.map i) (i a) (i b) (i c) ⊆ (triple G a b c).image i := by
    intro w hw
    obtain ⟨wa,wb,wc⟩ := mem_triple.mp hw
    obtain ⟨d,l,dl,da,rfl⟩ := (map_adj i G _ _).mp wa
    obtain ⟨e,m,em,eb,ml⟩ := (map_adj i G _ _).mp wb
    obtain ⟨g,n,gn,gc,nl⟩ := (map_adj i G _ _).mp wc
    rw [i.injective da] at dl
    rw [i.injective eb,i.injective ml] at em
    rw [i.injective gc,i.injective nl] at gn
    exact mem_image.mpr ⟨l,mem_triple.mpr ⟨dl,em,gn⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (s abc))

theorem host (hp : p.Prime) (lp : 2 < p) (v : p^3 ≤ n) :
    ∃ J : SimpleGraph (Fin n), No33 J ∧ p^4*(p-1) ≤ 2*J.edgeSet.ncard := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨G,h,e⟩ := field_host p lp
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (ZMod p × ZMod p × ZMod p) ≤ Fintype.card (Fin n) by
      rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,Fintype.card_fin]
      exact (show p*(p*p) = p^3 by ring).le.trans v)
  exact ⟨G.map i,h.push i,by
    rw [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective]
    exact e⟩

#print axioms No33.push
#print axioms host
end Bounds766.Brown
