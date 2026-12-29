import ErdosGraph3.ForcingMin
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import ErdosGraph3.PackCommon

/-!
# Complete cuts and their pullbacks

All graphs on a given number of vertices have the same vertex
type. Pulling a complete cut back along an embedding produces
a labelled bipartition of the pattern, including its isolates.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

variable {s t d : ℕ} {A : Finset (Fin k)} {B : Finset (Fin n)}

open Bounds567.Packing

def across (A : Finset (Fin k)) : SimpleGraph (Fin k) where
  Adj x y := x ∈ A ∧ y ∉ A ∨ x ∉ A ∧ y ∈ A
  symm := ⟨fun _ _ h => h.elim (fun r => .inr r.symm) (fun r => .inl r.symm)⟩
  loopless := ⟨fun _ h => h.elim (fun r => r.2 r.1) (fun r => r.1 r.2)⟩

lemma across_bipartite (A : Finset (Fin k)) :
    (across A).IsBipartiteWith ↑A ↑(Aᶜ) := by
  constructor
  · exact Set.disjoint_left.mpr (fun _ u v => mem_compl.mp v u)
  intro x y h
  simpa only [mem_coe,mem_compl,across] using h

lemma across_degree {x : Fin k} (u : x ∈ A) : (across A).degree x = #(Aᶜ) := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  rw [mem_neighborFinset, mem_compl]
  simp [across,u]

theorem across_size (A : Finset (Fin k)) : (across A).edgeSet.ncard = #A * #(Aᶜ) := by
  rw [edges,← isBipartiteWith_sum_degrees_eq_card_edges (s := A) (t := Aᶜ)
    (across_bipartite A)]
  exact (sum_congr rfl fun _ hx => across_degree hx).trans (by simp)

lemma across_total (A : Finset (Fin k)) : #A + #(Aᶜ) = k := by
  simp

lemma pullback (h : H ⊑ across B) : ∃ A, H ≤ across A := by
  obtain ⟨f⟩ := h
  refine ⟨univ.filter (fun x => f x ∈ B),?_⟩
  intro x y r
  have v : (across B).Adj (f x) (f y) := f.toHom.map_rel' r
  simpa [across] using v

theorem across_completePair (u : #A ≤ s) (v : #(Aᶜ) ≤ t) :
    across A ⊑ completePair s t := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin s) by simpa using u)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Aᶜ : Finset (Fin k)) ≤ Fintype.card (Fin t) by simpa only [Fintype.card_coe, Fintype.card_fin] using v)
  let f : Fin k → Fin s ⊕ Fin t := fun x =>
    if h : x ∈ A then .inl (i ⟨x,h⟩) else .inr (j ⟨x,mem_compl.mpr h⟩)
  have inj : Function.Injective f := by
    intro x y h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [f,hx,hy] at h
    · exact h
    · exact h
  refine ⟨⟨⟨f,?_⟩,inj⟩⟩
  intro x y r
  rcases r with ⟨u,v⟩ | ⟨u,v⟩ <;> simp [f,u,v,completePair]

#print axioms across_size
#print axioms pullback
#print axioms across_completePair
end Bounds766
