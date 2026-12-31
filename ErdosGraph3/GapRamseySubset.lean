import ErdosGraph3.GapRamseyForces

/-!
# Using an arbitrary host subset

Relabel a subset by an embedding from the finite
ordinal. This lets the threshold apply to induced
subgraphs without changing the ambient vertex type.
-/

noncomputable section
namespace RamseyGaps
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

lemma Limited.pull [Fintype W] (g : Limited G S m) {H : SimpleGraph W}
    (f : W ↪ V) (a : ∀ w, f w ∈ S)
    (b : ∀ ⦃x y⦄, H.Adj x y → G.Adj (f x) (f y)) : Limited H univ m := by
  intro T _ i
  have e : T.map f ⊆ S := by
    intro z j
    obtain ⟨w,_,rfl⟩ := mem_map.mp j
    exact a w
  have c : G.IsClique ((T.map f) : Set V) := by
    intro x j y l d
    obtain ⟨u,s,rfl⟩ := mem_map.mp j
    obtain ⟨v,t,rfl⟩ := mem_map.mp l
    exact b (i s t (fun z => d (congrArg f z)))
  simpa only [card_map] using g e c

theorem Avoid.small (g : Avoid G S m n) : #S < R (m+1) (n+1) := by
  by_contra! h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (R (m+1) (n+1))) ≤ Fintype.card S by simpa using h)
  let f := e.trans (Function.Embedding.subtype (· ∈ S))
  have a : ∀ w, f w ∈ S := fun w => (e w).2
  apply universal m n (G.comap f)
  exact ⟨g.1.pull f a (fun _ _ i => i),g.2.pull f a
    (fun _ _ i => ⟨f.injective.ne i.1,i.2⟩)⟩

lemma positive (m n : ℕ) : 0 < R (m+1) (n+1) := by
  have g : Avoid (⊥ : SimpleGraph (Fin 0)) ∅ m n := by
    constructor <;> intro T e _ <;> simp [subset_empty.mp e]
  simpa using g.small
#print axioms Avoid.small
#print axioms positive
end RamseyGaps
