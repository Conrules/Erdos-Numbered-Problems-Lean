import ErdosGraph3.LocalDensityFamily

/-!
# Using a valid assignment

A red graph obeying the short constraints has at most r edges
in every p-set. Its blue complement meets the required local
condition. The long constraints control the blue clique number.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps.Local RamseyGaps.Biased

variable [Fintype V] {F : Finset (Finset V)}

lemma safe_red (u : safe (excess univ p r) F) : Limit (red F) p r := by
  intro S e
  by_contra! t
  obtain ⟨B,i,b⟩ := exists_subset_card_eq t
  apply u B (mem_biUnion.mpr ⟨S.powersetCard 2,
    mem_image.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,e⟩,rfl⟩,
    mem_powersetCard.mpr ⟨fun _ j => (mem_edges.mp (i j)).1,b⟩⟩)
  intro E j
  obtain ⟨x,_,y,_,h,rfl⟩ := edge_rep (i j)
  exact h.2

lemma safe_blue (u : F ∈ valid (excess univ p r) (cliques univ (k+1))
    (univ.powersetCard 2)) : Limited (red F)ᶜ univ k := by
  rw [limited_iff]
  intro S e
  apply (mem_valid.mp u).2.2 (S.powersetCard 2) (mem_image.mpr
    ⟨S,mem_powersetCard.mpr ⟨subset_univ _,e.card_eq⟩,rfl⟩)
  intro E i
  refine difference (mem_powersetCard.mpr
    ⟨subset_univ _,(mem_powersetCard.mp i).2⟩) ?_
  obtain ⟨x,a,y,b,c,rfl⟩ := Local.pair_rep i
  exact fun t => (e.isClique a b c).2 ⟨c,t⟩

theorem witness {F : Finset (Finset (Fin n))} (e : r+q = p.choose 2)
    (u : F ∈ valid (excess univ p r) (cliques univ (k+1)) (univ.powersetCard 2)) :
    H p q n ≤ k :=
  H_upper ((local_iff e).mpr (safe_red (mem_valid.mp u).2.1)) (safe_blue u)
#print axioms safe_red
#print axioms safe_blue
#print axioms witness
end Bounds667
