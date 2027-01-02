import ErdosGraph3.LocalFlagFirst

/-!
# Applying the clique guarantee on a subset

Relabel a subset of a locally dense host by a finite ordinal.
The local property only needs to hold on this subset.
-/

noncomputable section
namespace Bounds667.Propagation
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Flags (Dense shrink)
variable {u v z C : ℝ}

lemma pull_count {W : Type} (G : SimpleGraph V) (f : W ↪ V) (B : Finset W) :
    #(edges G (B.map f)) ≤ #(edges (G.comap f) B) := by
  have a : edges G (B.map f) ⊆ (edges (G.comap f) B).image (fun T => T.map f) := by
    intro E h
    obtain ⟨x,i,y,j,e,rfl⟩ := edge_rep h
    obtain ⟨s,b,rfl⟩ := mem_map.mp i
    obtain ⟨t,g,rfl⟩ := mem_map.mp j
    exact mem_image.mpr ⟨{s,t},to_pair (G := G.comap f) b g e,by simp⟩
  exact (card_le_card a).trans card_image_le

theorem on_subset (g : Limited G S k) (h : Dense G S p q) :
    H p q #S ≤ k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin #S) ≤ Fintype.card S by simp)
  let f := e.trans (Function.Embedding.subtype (· ∈ S))
  have i : ∀ w, f w ∈ S := fun w => (e w).2
  apply H_upper (G := G.comap f) _ (g.pull f i (fun _ _ u => u))
  intro B t
  rw [← card_edges]
  apply le_trans _ (pull_count G f B)
  apply h _ _ (by rwa [card_map])
  intro x j
  obtain ⟨s,_,rfl⟩ := mem_map.mp j
  exact i s

#print axioms pull_count
#print axioms on_subset
end Bounds667.Propagation
