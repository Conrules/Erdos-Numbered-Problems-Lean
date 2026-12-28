import ErdosGraph3.SizeBase
import Mathlib.Data.Finset.Powerset

/-!
# Common neighbourhoods and complete bipartite graphs

Encoding the K_{s,s} obstruction by the size of a common neighbourhood
also accounts for disjointness of the two sets, since loops are absent.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {s t : ℕ}

abbrev completePair (s t : ℕ) : SimpleGraph (Fin s ⊕ Fin t) :=
  completeBipartiteGraph (Fin s) (Fin t)

def Restricted (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∀ U B : Finset V, #U = s → (∀ u ∈ U, ∀ z ∈ B, G.Adj u z) → #B ≤ t

lemma pair_of_adj {U B : Finset V} (su : s ≤ #U) (sb : t ≤ #B)
    (adj : ∀ u ∈ U, ∀ z ∈ B, G.Adj u z) : completePair s t ⊑ G := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s) ≤ Fintype.card U by simpa using su)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card B by simpa using sb)
  let f : Fin s ⊕ Fin t → V := Sum.elim (fun x => (i x).val) (fun x => (j x).val)
  have e (x : Fin s) (y : Fin t) : G.Adj (i x).val (j y).val :=
    adj _ (i x).property _ (j y).property
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (i.injective (Subtype.ext h))
    · exact ((e x y).ne h).elim
    · exact ((e y x).ne h.symm).elim
    · exact congrArg Sum.inr (j.injective (Subtype.ext h))
  have hom : ∀ ⦃x y⦄, (completePair s t).Adj x y → G.Adj (f x) (f y) := by
    rintro (x|x) (y|y) h
    · simp [completePair,completeBipartiteGraph] at h
    · exact e x y
    · exact (e y x).symm
    · simp [completePair,completeBipartiteGraph] at h
  exact ⟨⟨⟨f,fun h => hom h⟩,inj⟩⟩

lemma restricted_of_missing {c : ℕ} (sc : s ≤ c)
    (no : ¬ completePair s (t+1) ⊑ G) : Restricted G c t := by
  intro U B sz adj
  exact le_of_not_gt (fun h => no (pair_of_adj (sc.trans_eq sz.symm) h adj))

lemma Restricted.mono (h : Restricted G s t) {c k : ℕ} (sc : s ≤ c) (tk : t ≤ k) :
    Restricted G c k := by
  intro U B sz adj
  obtain ⟨S,sub,eq⟩ := exists_subset_card_eq (sc.trans_eq sz.symm)
  exact (h S B eq (fun u hu => adj u (sub hu))).trans tk

#print axioms pair_of_adj
#print axioms restricted_of_missing
#print axioms Restricted.mono
end Bounds567.Packing
