import ErdosGraph3.ConfigBound
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sum

/-!
# Varying the sizes of disjoint stars

There are t centers with d ordinary slots each and b extra
slots placed on a single center. Every set of edges using
a centers has size at most da+b. Each edge also has h
private vertices to guarantee distinctness.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

lemma centers (p : 0 < t) (q : m ≤ d*t+b) :
    ∃ c : Fin m → Fin t, ∀ S : Finset (Fin m), #S ≤ d * #(S.image c) + b := by
  have y : Fintype.card (Fin m) ≤ Fintype.card ((Fin d × Fin t) ⊕ Fin b) := by
    simpa using q
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le y
  let c (i : Fin m) : Fin t := Sum.elim Prod.snd (fun _ => ⟨0,p⟩) (u i)
  refine ⟨c,fun S => ?_⟩
  have i : S.map u ⊆ ((univ : Finset (Fin d)) ×ˢ S.image c).disjSum univ := by
    intro z m
    obtain ⟨j,k,rfl⟩ := mem_map.mp m
    cases e : u j with
    | inr v => exact inr_mem_disjSum.mpr (mem_univ _)
    | inl v =>
      refine inl_mem_disjSum.mpr (mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨j,k,?_⟩⟩)
      simp [c,e]
  simpa using card_le_card i

abbrev Place (m h t n : ℕ) := ((Fin m × Fin h) ⊕ Fin t) ↪ Fin n

lemma place (p : h*m+t ≤ n) : Nonempty (Place m h t n) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [mul_comm] using p

def petal (u : Place m h t n) (c : Fin m → Fin t) (i : Fin m) : Finset (Fin n) :=
  ((({i} : Finset (Fin m)) ×ˢ univ).disjSum {c i}).map u

variable (u' : Place m h t n) (C : Fin m → Fin t)

lemma petal_size (i : Fin m) : #(petal u' C i) = h+1 := by simp [petal]

lemma distinct_petals (p : 0 < h) : Function.Injective (petal u' C) := by
  intro i j w
  let x : Fin h := ⟨0,p⟩
  have a : u' (Sum.inl (i,x)) ∈ petal u' C i := by simp [petal]
  rw [w] at a
  symm
  simpa [petal] using a

#print axioms centers
#print axioms place
#print axioms petal_size
#print axioms distinct_petals
end Bounds1157
