import ErdosGraph3.RatioProductMinimum

/-!
# Realizing the minimum product

The complement clique number is the independence number. The finite
minimum is attained by a graph on the given vertex set.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma limited_num [Fintype V] (G : SimpleGraph V) :
    Limited G univ G.cliqueNum := fun _ _ h => h.card_le_cliqueNum

lemma num_le [Fintype V] (h : Limited G univ s) : G.cliqueNum ≤ s := by
  obtain ⟨S,a⟩ := G.exists_isNClique_cliqueNum
  exact a.card_eq ▸ h (subset_univ _) a.isClique

lemma num_pos (G : SimpleGraph (Fin n)) (i : 0 < n) : 0 < G.cliqueNum :=
  (limited_num G).pos (mem_univ (⟨0,i⟩ : Fin n))

lemma product_le (G : SimpleGraph (Fin n)) : p n ≤ G.cliqueNum * Gᶜ.cliqueNum := by
  have g : Avoid G univ G.cliqueNum Gᶜ.cliqueNum := ⟨limited_num G,limited_num _⟩
  simpa using avoid g

theorem attained (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.cliqueNum * Gᶜ.cliqueNum = p n := by
  obtain ⟨s,t,h,e⟩ := realize n
  obtain ⟨G,g⟩ := witness h
  exact ⟨G,le_antisymm ((Nat.mul_le_mul (num_le g.1) (num_le g.2)).trans_eq e) (product_le G)⟩

theorem minimum (n : ℕ) : p n = ⨅ G : SimpleGraph (Fin n), G.cliqueNum * Gᶜ.cliqueNum := by
  obtain ⟨G,g⟩ := attained n
  exact le_antisymm (le_ciInf product_le) ((ciInf_le (OrderBot.bddBelow _) G).trans_eq g)
#print axioms product_le
#print axioms attained
#print axioms minimum
end Bounds627
