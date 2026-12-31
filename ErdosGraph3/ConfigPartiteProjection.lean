import ErdosGraph3.ConfigPartiteOrders
import ErdosGraph3.ConfigPartiteForce

/-!
# The coordinate projection on a lifted edge

Every edge has all r colours and projects to an original
edge. Uniformity ensures that the projection is injective
within any single lifted edge.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

variable [Fintype V]

lemma copied_uniform (H : Finset (Finset V)) (r : ℕ) : Uniform (copied H r) r := by
  intro e m
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  rw [tagged,card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1),
    card_univ,Fintype.card_fin]

lemma copied_all (H : Finset (Finset V)) (r : ℕ) : rainbow Prod.fst (copied H r) = copied H r := by
  apply filter_true_of_mem
  intro e m
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  exact fun i => ⟨(i,z i),mem_image_of_mem _ (mem_univ i),rfl⟩

lemma projected {D : Finset (Fin r × V)} (m : D ∈ copied H r) : D.image Prod.snd ∈ H := by
  obtain ⟨z,t,rfl⟩ := mem_image.mp m
  rw [untag]
  exact (mem_filter.mp t).2

theorem projected_inj {D : Finset (Fin r × V)} (p : Uniform H r) (m : D ∈ copied H r) :
    Set.InjOn Prod.snd (↑D : Set (Fin r × V)) := by
  apply card_image_iff.mp
  rw [p (projected m),copied_uniform H r m]

#print axioms copied_uniform
#print axioms copied_all
#print axioms projected
#print axioms projected_inj
end Bounds1157.Partite
