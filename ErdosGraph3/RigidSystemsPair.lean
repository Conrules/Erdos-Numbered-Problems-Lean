import ErdosGraph3.RigidSystemsLabel

/-!
# Support under a cap of two

Any two transversals meet in one point. Every point in their
total union belongs to exactly two indexed members.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {V W : Type} {C : SimpleGraph W} {G : SimpleGraph V}
  {n d k t : ℕ} {A B : Finset V} {S T X Y Z D P Q : Finset W}
  {v w : W} {x y r : V} {F : Fin n → Finset W}


variable {i j : Fin n}

theorem Family.singleton (h : Family C T n 2 F) (e : i ≠ j) : #(F i ∩ F j) = 1 := by
  obtain ⟨f,t,b⟩ := h.label i
  have w : ∀ k, k ≠ i → (f k ∈ F j ↔ j = k) := by
    intro k q
    have a : j ∈ incidence F (f k) ↔ f k ∈ F j := by simp [incidence]
    rw [← a,b _ q]
    simp [e.symm]
  apply card_eq_one.mpr
  refine ⟨f j,?_⟩
  ext v
  rw [mem_inter,mem_singleton,t]
  constructor
  · rintro ⟨a,m⟩
    obtain ⟨k,u,rfl⟩ := mem_image.mp a
    exact congrArg f ((w k (mem_erase.mp u).1).mp m).symm
  rintro rfl
  exact ⟨mem_image_of_mem f (mem_erase.mpr ⟨e.symm,mem_univ _⟩),(w j e.symm).mpr rfl⟩

theorem Family.exactly_two (h : Family C T n 2 F) (a : v ∈ univ.biUnion F) :
    #(incidence F v) = 2 := by
  obtain ⟨i,_,r⟩ := mem_biUnion.mp a
  obtain ⟨f,t,b⟩ := h.label i
  rw [t] at r
  obtain ⟨k,u,rfl⟩ := mem_image.mp r
  rw [b _ (mem_erase.mp u).1,card_pair (mem_erase.mp u).1.symm]

#print axioms Family.singleton
#print axioms Family.exactly_two
end Bounds545.Rigid
