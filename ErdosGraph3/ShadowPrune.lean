import ErdosGraph3.ShadowGuard

/-!
# Deleting at most n/2 triples to ensure linearity

At each step keep one centre, discard all its other
cluster members, and charge the loss to four vertices
that cannot be involved in later conflicts.
See Wu and Peng, Proposition 2, for this coefficient.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

theorem select {H : Finset (Finset V)} {S : Finset V} (h : BES H) (t : Guard H S) :
    ∃ F ⊆ H, Linear F ∧ 2*#H ≤ 2*#F + #S := by
  by_cases k : Linear H
  · exact ⟨H,Subset.rfl,k,by omega⟩
  obtain ⟨e,p,f,q,a⟩ := non_linear k
  have c : cluster H e ⊆ H := filter_subset _ _
  have b : H \ cluster H e ⊆ H := sdiff_subset
  have m := card_sdiff_add_card_eq_card (t p q a)
  have l := near_size h p q a
  obtain ⟨F,d,u,v⟩ := select (h.mono b) (shrink_guard h t p q a)
  refine ⟨insert e F,insert_subset p (d.trans b),restore_center u d,?_⟩
  have ne : e ∉ F := fun g => (mem_sdiff.mp (d g)).2 (center h p)
  rw [card_insert_of_notMem ne]
  have := card_sdiff_add_card_eq_card c
  have := cluster_small h p
  omega
termination_by #S
decreasing_by omega

theorem linearize [Fintype V] (h : BES H) :
    ∃ F ⊆ H, Linear F ∧ 2*#H ≤ 2*#F + Fintype.card V := by
  rw [← card_univ]
  exact select h (fun _ _ _ _ _ => subset_univ _)

#print axioms select
#print axioms linearize
end Bounds1178
