import ErdosGraph3.RatioColorLower

/-!
# Removing a maximum independent set

For every nonempty induced subgraph, the number of vertices removed
is at least the minimum product at that order divided by the original
clique number.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

def sets (G : SimpleGraph V) (S : Finset V) :=
  S.powerset.filter fun T : Finset V => Gᶜ.IsClique (T : Set V)

lemma maximal (G : SimpleGraph V) (S : Finset V) :
    ∃ T ⊆ S, Gᶜ.IsClique (T : Set V) ∧ Limited Gᶜ S #T := by
  have e : (sets G S).Nonempty := ⟨∅,by simp [sets]⟩
  obtain ⟨T,g,i⟩ := (sets G S).exists_max_image card e
  obtain ⟨l,v⟩ := mem_filter.mp g
  exact ⟨T,mem_powerset.mp l,v,fun X j h => i X (mem_filter.mpr ⟨mem_powerset.mpr j,h⟩)⟩

lemma remove_large [Fintype V] (G : SimpleGraph V) (h : S.Nonempty) :
    ∃ T ⊆ S, Gᶜ.IsClique (T : Set V) ∧
      0 < #T ∧ p #S ≤ G.cliqueNum * #T := by
  obtain ⟨T,i,j,g⟩ := maximal G S
  obtain ⟨x,l⟩ := h
  exact ⟨T,i,j,g.pos l,avoid ⟨(limited_num G).restrict (subset_univ _),g⟩⟩
#print axioms maximal
#print axioms remove_large
end Bounds627
