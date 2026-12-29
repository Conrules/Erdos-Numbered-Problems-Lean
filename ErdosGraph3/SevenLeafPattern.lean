import ErdosGraph3.SquaresSix
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Extending a copy by a pendant edge

Adjoin a new leaf at a chosen vertex. Any copy of the old
pattern whose anchor has at least k neighbours extends to a
copy of the augmented pattern.
-/

noncomputable section
namespace Bounds766.Leaf
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
  {k l n : ℕ} {H : SimpleGraph (Fin k)} {a b : Fin k}

def shift (k : ℕ) : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective k⟩

lemma new_index (i : Fin k) : shift k i ≠ Fin.last k := by
  intro h
  have t : i.val = k := congrArg Fin.val h
  exact i.isLt.ne t

def attach (H : SimpleGraph (Fin k)) (a : Fin k) : SimpleGraph (Fin (k+1)) :=
  edge (shift k a) (Fin.last k) ⊔ H.map (shift k)

lemma attached_size (H : SimpleGraph (Fin k)) (a : Fin k) :
    (attach H a).edgeSet.ncard = H.edgeSet.ncard + 1 := by
  have missing : s(shift k a,Fin.last k) ∉ (H.map (shift k)).edgeSet := by
    rw [mem_edgeSet,map_adj]
    rintro ⟨_,j,_,_,h⟩
    exact new_index j h
  rw [attach,edgeSet_sup,edgeSet_edge_of_ne (new_index a),Set.singleton_union,
    Set.ncard_insert_of_notMem missing,edgeSet_map,
    Set.ncard_image_of_injective _ (shift k).sym2Map.injective]

lemma outside (i : Fin k ↪ V) (h : k ≤ D G (i a)) :
    ∃ v, v ∉ Set.range i ∧ G.Adj (i a) v := by
  by_contra! bad
  have s : ns G (i a) ⊆ (univ.erase a).image i := by
    intro v hv
    have adj := mem_ns.mp hv
    have t : v ∈ Set.range i := by_contra fun n => bad v n adj
    obtain ⟨b,rfl⟩ := t
    exact mem_image.mpr ⟨b,mem_erase.mpr ⟨fun e => adj.ne (congrArg i e.symm),mem_univ _⟩,rfl⟩
  have q := h.trans ((card_le_card s).trans card_image_le)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at q
  have := a.isLt
  omega

theorem extend (i : Fin k ↪ V) (c : H ≤ G.comap i) (h : k ≤ D G (i a)) :
    attach H a ⊑ G := by
  obtain ⟨v,t,r⟩ := outside i h
  let j := Fin.Embedding.snoc i t
  have p (x : Fin k) : j (shift k x) = i x := Fin.Embedding.snoc_castSucc
  have q : j (Fin.last k) = v := Fin.Embedding.snoc_last
  refine isContained_iff_exists_le_comap.mpr ⟨j,?_⟩
  rw [attach,sup_le_iff,edge_le_iff,map_le_iff_le_comap (shift k)]
  refine ⟨Or.inr ?_,?_⟩
  · rw [comap_adj,p,q]
    exact r
  intro x y e
  rw [comap_adj,comap_adj,p,p]
  exact c e

#print axioms attached_size
#print axioms extend
end Bounds766.Leaf
