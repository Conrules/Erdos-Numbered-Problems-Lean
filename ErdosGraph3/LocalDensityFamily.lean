import ErdosGraph3.LocalDensityClique

/-!
# Forbidding a prescribed number of edges on p vertices

Impose one constraint on each collection of r+1 edges supported
by a set of p vertices. An upper bound on the number of sets
through an edge also controls the number of constraints.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps.Local
variable {F U D : Finset (Finset V)}

def excess (P : Finset V) (p r : ℕ) :=
  (cliques P p).biUnion fun T => T.powersetCard (r+1)

lemma make_active (i : B ∈ F) (j : x ∈ B) (a : B ⊆ S) : B ∈ active F S x :=
  mem_filter.mpr ⟨i,j,a⟩

lemma excess_active (i : F ∈ active (excess P p r) U E) :
    F ∈ (active (cliques P p) (P.powersetCard 2) E).biUnion
      (fun T => T.powersetCard (r+1)) := by
  obtain ⟨j,e,_⟩ := active_mem i
  obtain ⟨T,a,b⟩ := mem_biUnion.mp j
  refine mem_biUnion.mpr ⟨T,make_active a ((mem_powersetCard.mp b).1 e) ?_,b⟩
  obtain ⟨S,l,rfl⟩ := mem_image.mp a
  intro A h
  obtain ⟨s,c⟩ := mem_powersetCard.mp h
  exact mem_powersetCard.mpr ⟨s.trans (mem_powersetCard.mp l).1,c⟩

theorem system (P : Finset V) (p r : ℕ) :
    System (excess P p r) r (((#P-2).choose (p-2))*((p.choose 2).choose (r+1))) := by
  constructor
  · intro F i
    obtain ⟨T,_,a⟩ := mem_biUnion.mp i
    exact (mem_powersetCard.mp a).2
  intro U E
  have h := card_le_card (show active (excess P p r) U E ⊆
      (active (cliques P p) (P.powersetCard 2) E).biUnion
        (fun T => T.powersetCard (r+1)) from fun _ i => excess_active i)
  refine (h.trans card_biUnion_le).trans ?_
  refine (sum_le_sum (g := fun _ => (p.choose 2).choose (r+1)) fun T i => ?_).trans ?_
  · obtain ⟨S,a,_,_,c,rfl⟩ := in_active i
    rw [card_powersetCard,card_powersetCard,c]
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (edge_degree _ _ _ _)
#print axioms excess_active
#print axioms system
end Bounds667
