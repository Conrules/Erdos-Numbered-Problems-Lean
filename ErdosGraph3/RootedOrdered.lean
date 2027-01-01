import ErdosGraph3.RootedBound

/-!
# Attaching trees of arbitrary depth to a clique

The rank need only order the vertices along each added
edge. Every extra vertex is allowed at most one neighbour
in the core and the preceding extra vertices combined.
There is no bound on the branching of a rooted tree.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

open Bounds87

lemma grows_of_rank (p : V → ℕ)
    (h : ∀ x ∈ B, End G (A ∪ B.filter (fun y => p y ≤ p x)) x) :
    Grows G A B := by
  intro T t a
  obtain ⟨x,i,s⟩ := T.exists_max_image p a
  exact ⟨x,i,(h x (t i)).mono (union_subset_union Subset.rfl
    (fun _ j => mem_filter.mpr ⟨t j,s _ j⟩))⟩

variable [Fintype V]

theorem clique_forest (l : 128 ≤ n) (c : G.IsNClique n A)
    (s : #(univ \ A) < n) (h : Grows G A (univ \ A)) :
    diagonalGraphRamsey G = RamseyGaps.diag n := by
  have g : Pattern G A (univ \ A) :=
    ⟨sdiff_disjoint.symm,s.trans_eq c.card_eq.symm,h⟩
  exact Nat.le_antisymm (g.diagonal (by ext; simp) l c.card_eq)
    (clique_lower (c.card_eq ▸ c.isClique.card_le_cliqueNum))

theorem ordered_forest (l : 128 ≤ n) (c : G.IsNClique n A)
    (s : Fintype.card V < 2*n) (p : V → ℕ)
    (h : ∀ x ∉ A, End G (A ∪ (univ \ A).filter (fun y => p y ≤ p x)) x) :
    diagonalGraphRamsey G = RamseyGaps.diag n := by
  refine clique_forest l c ?_ (grows_of_rank p (fun _ i => h _ (mem_sdiff.mp i).2))
  have y := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ,c.card_eq] at y
  omega

#print axioms grows_of_rank
#print axioms clique_forest
#print axioms ordered_forest
end Bounds545.Forest
