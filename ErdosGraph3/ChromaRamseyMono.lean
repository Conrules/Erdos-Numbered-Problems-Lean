import ErdosGraph3.ChromaRamseyBase

/-!
# Embedding and clique comparisons for graph Ramsey numbers

A counterexample on any finite type gives a strict lower
bound. Every clique in the target graph then gives a
diagonal lower bound.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V] [Fintype W]

lemma avoid_lower [Fintype U] (C : SimpleGraph U) (g : G.Free C) (h : H.Free Cᶜ) :
    Fintype.card U < graphRamsey G H := by
  by_contra! e
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (graphRamsey G H)) ≤ Fintype.card U by simpa)
  rcases hits G H (C.comap f) with l|r
  · exact g (l.trans ⟨⟨⟨f,fun a => a⟩,f.injective⟩⟩)
  exact h (r.trans ⟨⟨⟨f,fun a => ⟨f.injective.ne a.1,a.2⟩⟩,f.injective⟩⟩)

omit [Fintype W] in
lemma mono (e : H ⊑ G) : diagonalGraphRamsey H ≤ diagonalGraphRamsey G :=
  hit_upper fun C => (hits G G C).imp e.trans e.trans

lemma order (G : SimpleGraph V) : Fintype.card V ≤ diagonalGraphRamsey G := by
  have f {C : SimpleGraph (Fin (diagonalGraphRamsey G))} (e : G ⊑ C) :
      Fintype.card V ≤ diagonalGraphRamsey G := by
    obtain ⟨u⟩ := e
    simpa using Fintype.card_le_of_embedding u.toEmbedding
  exact (hits G G ⊥).elim f f

lemma clique_lower (e : k ≤ G.cliqueNum) : diag k ≤ diagonalGraphRamsey G := by
  rw [←diag_eq]
  apply mono
  rw [← not_cliqueFree_iff_top_isContained]
  obtain ⟨s,h⟩ := G.exists_isNClique_cliqueNum
  exact fun w => h.not_cliqueFree (w.mono e)

lemma diag_mono (p : m ≤ k) : diag m ≤ diag k := by
  rw [←diag_eq,←diag_eq]
  exact mono (complete _ (by simpa))

#print axioms avoid_lower
#print axioms mono
#print axioms order
#print axioms clique_lower
#print axioms diag_mono
end Bounds87
