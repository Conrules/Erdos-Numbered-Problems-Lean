import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Erdős 766. How many edges survive in a fixed copy?

If G is a spanning subgraph of G' and G' contains H, then
pulling G back along that copy loses at most e(G') − e(G)
of the edges of H. We keep all vertices, including isolates.
The statement works for any number of edge changes.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

lemma edges (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

lemma cap (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n.choose 2 := by
  rw [edges]
  simpa using G.card_edgeFinset_le_card_choose_two

lemma full (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  rw [edges,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]

lemma intermediate (h : G ≤ G') (lo : G.edgeSet.ncard ≤ m) (hi : m ≤ G'.edgeSet.ncard) :
    ∃ F, G ≤ F ∧ F ≤ G' ∧ F.edgeSet.ncard = m := by
  rw [edges] at lo hi
  obtain ⟨s,u,v,w⟩ := exists_subsuperset_card_eq (edgeFinset_mono h) lo hi
  have q : (fromEdgeSet (s : Set (Sym2 (Fin n)))).edgeFinset = s := by
    ext e
    simp only [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    exact and_iff_left_of_imp fun he =>
      G'.edgeSet_subset_compl_diagSet (mem_edgeFinset.mp (v he))
  refine ⟨fromEdgeSet (s : Set (Sym2 (Fin n))),?_,?_,?_⟩
  · exact (le_fromEdgeSet_iff _ _).mpr (by rw [← coe_edgeFinset]; exact u)
  · exact (G'.fromEdgeSet_le).mpr fun _ he => mem_edgeFinset.mp (v he.1)
  · rw [edges,q,w]

lemma choose_edges (h : l ≤ H.edgeSet.ncard) : ∃ K ≤ H, K.edgeSet.ncard = l := by
  obtain ⟨K,_,k,w⟩ := intermediate (bot_le : (⊥ : SimpleGraph (Fin _)) ≤ H)
    (by simp) h
  exact ⟨K,k,w⟩

lemma enlarge (h : G.edgeSet.ncard ≤ m) (w : m ≤ n.choose 2) :
    ∃ F ≥ G, F.edgeSet.ncard = m := by
  obtain ⟨F,k,_,e⟩ := intermediate le_top h
    (by rw [full]; exact w)
  exact ⟨F,k,e⟩

theorem trace (sub : G ≤ G') (copy : H ⊑ G') :
    ∃ K ≤ H, K ⊑ G ∧ H.edgeSet.ncard + G.edgeSet.ncard ≤ K.edgeSet.ncard + G'.edgeSet.ncard := by
  obtain ⟨f⟩ := copy
  let K := H ⊓ G.comap f
  have sk : K ≤ H := inf_le_left
  refine ⟨K,sk,⟨⟨⟨f,fun h => h.2⟩,f.injective⟩⟩,?_⟩
  have b : #(H.edgeFinset \ K.edgeFinset) ≤ #(G'.edgeFinset \ G.edgeFinset) := by
    apply card_le_card_of_injOn (Sym2.map f.toHom) _ (Sym2.map.injective f.injective).injOn
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have w := mem_sdiff.mp he
      simp only [mem_edgeFinset, mem_edgeSet] at w
      apply Finset.mem_sdiff.mpr
      rw [Sym2.map_mk]
      simp only [mem_edgeFinset, mem_edgeSet]
      exact ⟨f.toHom.map_rel' w.1,fun h => w.2 ⟨w.1,h⟩⟩
  rw [card_sdiff_of_subset (edgeFinset_mono sk),card_sdiff_of_subset (edgeFinset_mono sub)] at b
  have := card_le_card (edgeFinset_mono sub)
  rw [edges,edges,edges,edges]
  omega

#print axioms intermediate
#print axioms trace
end Bounds766
