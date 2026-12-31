import ErdosGraph3.ConfigSampleBES

/-!
# Erdős 1158: balanced complete multipartite hypergraphs

A copy is an embedding of the product of the part index set
and a part, with every transversal present. This is the
finite convention in Formal Conjectures. Each copy gives
exactly r^t distinct transversals on tr vertices.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


abbrev transversal (f : Fin t × Fin r ↪ V) (z : Fin t → Fin r) :=
  univ.image (fun i => f (i,z i))

def ContainsBox (H : Finset (Finset V)) (t r : ℕ) : Prop :=
  ∃ f : Fin t × Fin r ↪ V, ∀ z : Fin t → Fin r, transversal f z ∈ H

def boxNumber (n t r : ℕ) : ℕ :=
  ((allEdges n t).powerset.filter (fun H => ¬ContainsBox H t r)).sup card

theorem distinct (f : Fin t × Fin r ↪ V) : Function.Injective (transversal f) := by
  intro z y h
  funext i
  have m : f (i,z i) ∈ transversal f y := h ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,w⟩ := mem_image.mp m
  obtain ⟨rfl,k⟩ := Prod.mk.inj (f.injective w)
  exact k.symm

theorem box_config (p : ContainsBox H t r) : Contains H (t*r) (r^t) := by
  obtain ⟨f,h⟩ := p
  let D := univ.map f
  refine ⟨D,by simp [D],?_⟩
  let F := univ.image (transversal f)
  have q : F ⊆ H.filter (· ⊆ D) := by
    intro e m
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    refine mem_filter.mpr ⟨h z,?_⟩
    intro x i
    obtain ⟨j,_,rfl⟩ := mem_image.mp i
    exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have b : #F = r^t := by
    rw [show F = _ from rfl,card_image_of_injective _ (distinct f)]
    simp
  exact b.ge.trans (card_le_card q)

theorem compare (n t r : ℕ) : ex n t (t*r) (r^t) ≤ boxNumber n t r := by
  apply Finset.sup_le
  intro H m
  obtain ⟨p,b⟩ := mem_filter.mp m
  exact Finset.le_sup (f := card) (mem_filter.mpr ⟨p,fun i => b (box_config i)⟩)

#print axioms distinct
#print axioms box_config
#print axioms compare
end Bounds1158
