import ErdosGraph3.HyperRamseyBase
import ErdosGraph3.GapLocalCliques
import ErdosGraph3.SkewTailLocal

/-!
# Local dependence in a complete uniform hypergraph

An r-edge belongs to at most choose(n-r,k-r) of the activated
constraints, including the one that has just been exposed.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Bounds563.Entropy RamseyGaps.Local

variable {V : Type} {P Q E : Finset V} {S T : Finset (Finset V)}
  {r k m n b : ℕ} {α : ℝ}

def blocks (P : Finset V) (r k : ℕ) :=
  (P.powersetCard k).image fun Q => Q.powersetCard r

lemma in_active (i : T ∈ active (blocks P r k) S E) :
    ∃ Q : Finset V, E ⊆ Q ∧ #E = r ∧ Q ⊆ P ∧ #Q = k ∧ Q.powersetCard r = T := by
  obtain ⟨j,h,_⟩ := active_mem i
  obtain ⟨Q,g,rfl⟩ := mem_image.mp j
  exact ⟨Q,(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,
    (mem_powersetCard.mp g).1,(mem_powersetCard.mp g).2,rfl⟩

lemma edge_degree (P : Finset V) (r k : ℕ) (S : Finset (Finset V)) (E : Finset V) :
    #(active (blocks P r k) S E) ≤ (#P-r).choose (k-r) := by
  rcases (active (blocks P r k) S E).eq_empty_or_nonempty with e|⟨T,i⟩
  · simp [e]
  obtain ⟨Q,h,u,v,_,_⟩ := in_active i
  have sub : active (blocks P r k) S E ⊆
      ((P \ E).powersetCard (k-r)).image (fun B => (B ∪ E).powersetCard r) := by
    intro B j
    obtain ⟨D,f,_,a,g,rfl⟩ := in_active j
    refine mem_image.mpr ⟨D \ E,mem_powersetCard.mpr ⟨sdiff_subset_sdiff a le_rfl,?_⟩,?_⟩
    · rw [card_sdiff_of_subset f,g,u]
    rw [sdiff_union_of_subset f]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_powersetCard,card_sdiff_of_subset (h.trans v),u]

theorem system_of_blocks (P : Finset V) (e : k.choose r = b+1) :
    System (blocks P r k) b ((#P-r).choose (k-r)) := by
  refine ⟨?_,edge_degree P r k⟩
  intro T i
  obtain ⟨Q,j,rfl⟩ := mem_image.mp i
  rw [card_powersetCard,(mem_powersetCard.mp j).2,e]

#print axioms edge_degree
#print axioms system_of_blocks
end Bounds562
