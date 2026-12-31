import ErdosGraph3.PartiteBase
import ErdosGraph3.SparseRankGraph
import ErdosGraph3.PackCommon
import Mathlib.Tactic.FinCases

/-!
# Erdős 714 and Erdős 1158 at uniformity two

The two sides of a bipartite copy are disjoint. A two-part
box in the associated family is equivalent to a copy of
K_{r,r} in the graph, with extra edges allowed.
-/

noncomputable section
namespace Bounds714
open Finset SimpleGraph Filter Bounds1158 Bounds567.Packing
open scoped Classical

variable {n r t s k q : ℕ} {H : Finset (Finset (Fin n))}
  {G : SimpleGraph (Fin n)} {ε c x : ℝ}

open Bounds766.Rank

def sides (z : Fin 2 × Fin r) : Fin r ⊕ Fin r :=
  if z.1 = 0 then .inl z.2 else .inr z.2

lemma sides_injective : Function.Injective (sides (r := r)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> simp [sides]


lemma in_transversal {V : Type} (f : Fin 2 × Fin r ↪ V) (z : Fin 2 → Fin r) (i : V) :
    i ∈ transversal f z ↔ ∃ j, f (j,z j) = i := by
  simp [transversal]

lemma transversal_pair (f : Fin 2 × Fin r ↪ Fin n) (z : Fin 2 → Fin r) :
    transversal f z = {f (0,z 0),f (1,z 1)} := by
  ext i
  rw [in_transversal,mem_insert,mem_singleton]
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := h
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

lemma as_box (p : completePair r r ⊑ graph H) : ContainsBox H 2 r := by
  obtain ⟨f⟩ := p
  let g : Fin 2 × Fin r ↪ Fin n :=
    ⟨fun z => f.toHom (sides z), f.injective.comp sides_injective⟩
  refine ⟨g,fun z => ?_⟩
  have a : (completePair r r).Adj (.inl (z 0)) (.inr (z 1)) := by
    simp [completePair,completeBipartiteGraph]
  rw [transversal_pair]
  exact (f.toHom.map_rel' a).2

lemma as_graph (p : ContainsBox H 2 r) : completePair r r ⊑ graph H := by
  obtain ⟨f,h⟩ := p
  let L := fun i => f (0,i)
  let R := fun i => f (1,i)
  have l : Function.Injective L := fun _ _ m => (Prod.mk.inj (f.injective m)).2
  have q : Function.Injective R := fun _ _ m => (Prod.mk.inj (f.injective m)).2
  refine pair_of_adj (U := univ.image L) (B := univ.image R)
    (by rw [card_image_of_injective _ l]; simp)
    (by rw [card_image_of_injective _ q]; simp) ?_
  intro a i b j
  obtain ⟨x,_,rfl⟩ := mem_image.mp i
  obtain ⟨y,_,rfl⟩ := mem_image.mp j
  refine ⟨fun m => (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj (f.injective m)).1,?_⟩
  have w := h (fun i => if i = 0 then x else y)
  rw [transversal_pair] at w
  exact w

#print axioms as_box
#print axioms as_graph
end Bounds714
