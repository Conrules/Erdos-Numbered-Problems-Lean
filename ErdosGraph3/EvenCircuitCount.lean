import ErdosGraph3.EvenCircuitClones
import ErdosGraph3.SevenRowsTransfer

/-!
# Transferring incidence counts to the extremal number

A cycle has no isolated vertices, so we can pad a construction
by isolated vertices. Distinct incidences give distinct edges.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

abbrev ex (n k : ℕ) := extremalNumber n (cycleGraph (2*k))

theorem padded [Fintype A] [NeZero k] {G : SimpleGraph A}
    (h : (cycleGraph (2*k)).Free G) (b : Fintype.card A ≤ n) : #G.edgeFinset ≤ ex n k := by
  have u := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin n) by simpa)
  have t : (cycleGraph (2*k)).Free (G.map i) := fun p =>
    h (Bounds766.Seven.reflect_copy (fun j => ⟨j+1,successor (by omega) j⟩) i p)
  have d := card_edgeFinset_le_extremalNumber t
  rw [Fintype.card_fin,← Set.ncard_coe_finset,coe_edgeFinset,edgeSet_map,
    Set.ncard_image_of_injective _ i.sym2Map.injective] at d
  rwa [← Set.ncard_coe_finset,coe_edgeFinset]

def link (a : P × L) : Sym2 (P ⊕ L) := s(Sum.inl a.1,Sum.inr a.2)

theorem link_injective : Injective (link (P := P) (L := L)) := by
  rintro ⟨p,l⟩ ⟨q,m⟩ e
  simp [link] at e
  exact Prod.ext e.1 e.2

theorem count [Fintype P] [Fintype L] [NeZero k]
    (h : (cycleGraph (2*k)).Free (graph R)) (b : Fintype.card P + Fintype.card L ≤ n)
    {E : Finset (P × L)} (u : ∀ a ∈ E, R a.1 a.2) : #E ≤ ex n k := by
  apply le_trans _ (padded h (by simpa using b))
  apply card_le_card_of_injOn link
  · intro i e
    exact mem_edgeFinset.mpr (u i e)
  exact link_injective.injOn

#print axioms padded
#print axioms link_injective
#print axioms count
end Bounds572
