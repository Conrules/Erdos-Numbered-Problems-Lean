import ErdosGraph3.ChromaRamseyCover
import Mathlib.Data.Fintype.BigOperators

/-!
# From Ramsey forcing to a cover of the edge assignments

Use a coordinate for every unordered pair of the host,
including the diagonal. The diagonal is ignored by every
test. Each copy contributes exactly as many constraints as
there are edges in the target.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V]

def pattern (G : SimpleGraph V) (f : V ↪ W) :=
  G.edgeFinset.image (Sym2.map f)

lemma pattern_card (G : SimpleGraph V) (f : V ↪ W) :
    #(pattern G f) = #G.edgeFinset :=
  card_image_of_injective _ (Sym2.map.injective f.injective)

lemma patterns {T : Finset (Sym2 W)} (h :
    G ⊑ fromEdgeSet (T : Set (Sym2 W)) ∨ G ⊑ (fromEdgeSet (T : Set (Sym2 W)))ᶜ) :
    ∃ f : V ↪ W, pattern G f ⊆ T ∨ Disjoint T (pattern G f) := by
  rcases h with h|h
  · obtain ⟨f⟩ := h
    refine ⟨f.toEmbedding,Or.inl ?_⟩
    intro z j
    obtain ⟨e,i,rfl⟩ := mem_image.mp j
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset,mem_edgeSet] at i
      have t := f.toHom.map_rel' i
      rw [fromEdgeSet_adj] at t
      exact t.1
  obtain ⟨f⟩ := h
  refine ⟨f.toEmbedding,Or.inr (disjoint_left.mpr ?_)⟩
  intro z l j
  obtain ⟨e,i,rfl⟩ := mem_image.mp j
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeFinset,mem_edgeSet] at i
    have v := f.toHom.map_rel' i
    apply v.2
    rw [fromEdgeSet_adj]
    exact ⟨l,v.1⟩

lemma cover_copies (h : Hits G G n) :
    2^#G.edgeFinset ≤ Fintype.card (V ↪ Fin n) * 2 :=
  covering (pattern G) (pattern_card G) (fun _ => patterns (h _))

theorem count (G : SimpleGraph V) :
    2^#G.edgeFinset ≤ diagonalGraphRamsey G ^ Fintype.card V * 2 := by
  have t := Fintype.card_le_of_injective (fun f : V ↪ Fin (diagonalGraphRamsey G) => (f : V → _))
    (fun _ _ e => Function.Embedding.ext (congrFun e))
  rw [Fintype.card_fun,Fintype.card_fin] at t
  exact (cover_copies (hits G G)).trans (Nat.mul_le_mul_right _ t)

#print axioms pattern_card
#print axioms patterns
#print axioms cover_copies
#print axioms count
end Bounds87
