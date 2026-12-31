import ErdosGraph3.GapLocalCost

/-!
# Constraints indexed by complete subgraphs

The variables are two-element sets of vertices. A fixed
edge lies in at most choose(N−2,k−2) activated constraints
regardless of the set of variables already present.
-/

noncomputable section
namespace RamseyGaps.Local
open Finset Real
open scoped Classical

variable {V : Type} {P Q E : Finset V} {S T : Finset (Finset V)}
  {m n k N b d : ℕ} {a z : ℝ}

def cliques (P : Finset V) (k : ℕ) :=
  (P.powersetCard k).image fun Q => Q.powersetCard 2

lemma active_mem {A : Type} {F : Finset (Finset A)} {U W : Finset A} {x : A}
    (i : W ∈ active F U x) : W ∈ F ∧ x ∈ W ∧ W ⊆ U := mem_filter.mp i

lemma in_active (i : T ∈ active (cliques P k) S E) :
    ∃ Q : Finset V, E ⊆ Q ∧ #E = 2 ∧ Q ⊆ P ∧ #Q = k ∧ Q.powersetCard 2 = T := by
  obtain ⟨j,h,_⟩ := active_mem i
  obtain ⟨Q,g,rfl⟩ := mem_image.mp j
  exact ⟨Q,(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,
    (mem_powersetCard.mp g).1,(mem_powersetCard.mp g).2,rfl⟩

lemma edge_degree (P : Finset V) (k : ℕ) (S : Finset (Finset V)) (E : Finset V) :
    #(active (cliques P k) S E) ≤ (#P-2).choose (k-2) := by
  rcases (active (cliques P k) S E).eq_empty_or_nonempty with e|⟨T,i⟩
  · simp [e]
  obtain ⟨Q,h,u,v,_,_⟩ := in_active i
  have r : active (cliques P k) S E ⊆
      ((P \ E).powersetCard (k-2)).image (fun B => (B ∪ E).powersetCard 2) := by
    intro B j
    obtain ⟨D,f,_,a,g,rfl⟩ := in_active j
    refine mem_image.mpr ⟨D \ E,mem_powersetCard.mpr ⟨sdiff_subset_sdiff a le_rfl,?_⟩,?_⟩
    · rw [card_sdiff_of_subset f,g,u]
    rw [sdiff_union_of_subset f]
  refine (card_le_card r).trans (card_image_le.trans ?_)
  rw [card_powersetCard,card_sdiff_of_subset (h.trans v),u]

theorem system_of_cliques (P : Finset V) (e : k.choose 2 = b+1) :
    System (cliques P k) b ((#P-2).choose (k-2)) := by
  refine ⟨?_,edge_degree P k⟩
  intro T i
  obtain ⟨Q,j,rfl⟩ := mem_image.mp i
  rw [card_powersetCard,(mem_powersetCard.mp j).2,e]
#print axioms edge_degree
#print axioms system_of_cliques
end RamseyGaps.Local
