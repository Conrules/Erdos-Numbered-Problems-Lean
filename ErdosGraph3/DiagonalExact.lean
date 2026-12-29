import ErdosGraph3.DiagonalCopy

/-!
# Erdős 766. The unique minimizer at eight vertices and thirteen edges

For n≥4^15 the minimum is exactly the Turán number of the
cube plus one long diagonal. Every minimizing pattern is
isomorphic to that graph. This identifies the minimizer
without assuming a pure power law for its Turán number.
-/

noncomputable section
namespace Bounds766.Diagonal
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open Bounds766.Growth Bounds766.Sampling
open scoped Classical

open Join
open scoped ENat

variable {n : ℕ} {H : SimpleGraph (Fin 8)}

lemma order : Fintype.card (Nodes 2 0) = 8 := cone_order 2 0
lemma edges13 : (cone 2 0).edgeSet.ncard = 13 := cone_edges 2 0

theorem classify (e : H.edgeSet.ncard = 13) (b : H.IsBipartite) (g : No33 H) :
    Nonempty (H ≃g cone 2 0) := by
  obtain ⟨u,v,h⟩ := layout b g e (Fintype.card_fin _)
  obtain ⟨i,w⟩ := isContained_iff_exists_le_comap.mp h.contained
  have sub : (cone 2 0).map i ≤ H := (map_le_iff_le_comap i _ _).mpr w
  have same : ((cone 2 0).map i).edgeSet.ncard = H.edgeSet.ncard := by
    rw [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective,edges13,e]
  have bij : Function.Bijective i := (Fintype.bijective_iff_injective_and_card i).mpr
    ⟨i.injective,order.trans (Fintype.card_fin _).symm⟩
  let f := Equiv.ofBijective i bij
  rw [← no_loss sub same.ge]
  exact ⟨(Iso.map f (cone 2 0)).symm⟩

theorem erdos_766_eight_thirteen (h : 1073741824 ≤ n) :
    minExtremalNumber n 8 13 = (extremalNumber n (cone 2 0) : ℕ∞) := by
  obtain ⟨H,e,v⟩ := minimum n (k := 8) (l := 13) (by decide)
  have a : extremalNumber n H ≤ fixed n 8 13 := by rw [fixed,← v,ENat.toNat_natCast]
  obtain ⟨b,g⟩ := restricted_minimizer h a
  obtain ⟨f⟩ := classify e b g
  rw [← v,extremalNumber_congr_right f]

theorem erdos_766_unique (h : 1073741824 ≤ n) (e : H.edgeSet.ncard = 13) :
    (extremalNumber n H : ℕ∞) = minExtremalNumber n 8 13 ↔
      Nonempty (H ≃g cone 2 0) := by
  constructor
  · intro v
    have a : extremalNumber n H ≤ fixed n 8 13 := by rw [fixed,← v,ENat.toNat_natCast]
    have w := restricted_minimizer h a
    exact classify e w.1 w.2
  rintro ⟨f⟩
  rw [erdos_766_eight_thirteen h,extremalNumber_congr_right f]

#print axioms classify
#print axioms erdos_766_eight_thirteen
#print axioms erdos_766_unique
end Bounds766.Diagonal
