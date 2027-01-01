import ErdosGraph3.RigidSystemsTarget

/-!
# Labelling a transversal by the other indices

Every two members meet. Under the multiplicity cap of two,
the n−1 other indices use distinct representatives. They
therefore exhaust each member of the family.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {V W : Type} {C : SimpleGraph W} {G : SimpleGraph V}
  {n d k t : ℕ} {A B : Finset V} {S T X Y Z D P Q : Finset W}
  {v w : W} {x y r : V} {F : Fin n → Finset W}


variable {i j l : Fin n}

lemma Family.two (h : Family C T n 2 F) (a : v ∈ F i) (b : v ∈ F j) (e : i ≠ j) :
    incidence F v = {i,j} := by
  have m : ({i,j} : Finset (Fin n)) ⊆ incidence F v := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨mem_univ _,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩⟩
  exact (eq_of_subset_of_card_le m (by rw [card_pair e]
                                       exact h.count _ ((h.sets i).sub a))).symm

theorem Family.label (h : Family C T n 2 F) (i : Fin n) :
    ∃ f : Fin n → W, F i = (univ.erase i).image f ∧
      ∀ j, j ≠ i → incidence F (f j) = {i,j} := by
  have t (j : Fin n) : ∃ v ∈ F i, v ∈ F j :=
    (h.sets j).meets _ (h.sets i).sub (h.sets i).clique (h.sets i).size
  choose f a b using t
  have l (j) (m : j ≠ i) : incidence F (f j) = {i,j} :=
    h.two (a j) (b j) m.symm
  refine ⟨f,?_,l⟩
  have u : Set.InjOn f (univ.erase i : Finset (Fin n)) := by
    intro j p k q r
    have z : j ∈ incidence F (f k) := r ▸ mem_filter.mpr ⟨mem_univ _,b j⟩
    rw [l k (mem_erase.mp q).1,mem_insert,mem_singleton] at z
    exact z.resolve_left (mem_erase.mp p).1
  refine (eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ => a j) ?_).symm
  rw [card_image_of_injOn u,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,(h.sets i).size]

#print axioms Family.two
#print axioms Family.label
end Bounds545.Rigid
