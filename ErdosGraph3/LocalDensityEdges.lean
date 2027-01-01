import ErdosGraph3.LocalDensityBase

/-!
# Induced edge counts and complements

Identify the unordered pairs with the edges of the induced graph,
then split all pairs into the graph and its complement.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

theorem card_edges (G : SimpleGraph V) (S : Finset V) :
    #(edges G S) = (G.induce (S : Set V)).edgeSet.ncard := by
  let J := G.induce (S : Set V)
  let g (e : Sym2 (S : Set V)) := e.toFinset.image Subtype.val
  have i : Function.Injective g := by
    intro u v e
    have l := (image_injective (Subtype.val_injective (p := fun x => x ∈ (S : Set V)))) e
    exact Sym2.ext fun x => by rw [← Sym2.mem_toFinset,l,Sym2.mem_toFinset]
  have a : J.edgeFinset.image g = edges G S := by
    ext E
    constructor
    · intro h
      obtain ⟨e,j,rfl⟩ := mem_image.mp h
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset,mem_edgeSet] at j
        simp only [g,Sym2.toFinset_mk_eq,image_insert,image_singleton]
        exact to_pair x.property y.property j
    intro h
    obtain ⟨x,a,y,b,e,rfl⟩ := edge_rep h
    refine mem_image.mpr ⟨s(⟨x,a⟩,⟨y,b⟩),mem_edgeFinset.mpr e,?_⟩
    simp only [g,Sym2.toFinset_mk_eq,image_insert,image_singleton]
  rw [← a,card_image_of_injective _ i]
  exact J.edgeFinset_card.trans Nat.card_eq_fintype_card.symm

lemma complement_edges (G : SimpleGraph V) (S : Finset V) :
    edges Gᶜ S = S.powersetCard 2 \ edges G S := by
  ext E
  by_cases h : E ∈ S.powersetCard 2
  · obtain ⟨x,a,y,b,e,rfl⟩ := Local.pair_rep h
    rw [Finset.mem_sdiff,pair_mem e,pair_mem e]
    simp [a,b,h,compl_adj,e]
  simp only [mem_edges,Finset.mem_sdiff,h,false_and]

theorem split (G : SimpleGraph V) (S : Finset V) :
    #(edges Gᶜ S) + #(edges G S) = (#S).choose 2 := by
  have a : edges G S ⊆ S.powersetCard 2 := filter_subset _ _
  rw [complement_edges,card_sdiff_add_card_eq_card a,card_powersetCard]
#print axioms card_edges
#print axioms complement_edges
#print axioms split
end Bounds667
