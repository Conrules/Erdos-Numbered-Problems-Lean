import ErdosGraph3.BookDegreeLog
import ErdosGraph3.TrianglePotentialCompare

/-!
# Graphs with few triangles on each edge

If xy is an edge, at most r neighbours of y lie inside the closed
neighbourhood of x. All remaining neighbours can serve as centres
whose closed neighbourhoods remove y but leave x.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

def Book (G : SimpleGraph V) (S : Finset V) (r : ℕ) :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → G.Adj x y → #(near G S x ∩ near G S y) < r

def weight (r : ℕ) (G : SimpleGraph V) (S : Finset V) := ∑ x ∈ S, f r (deg G S x)

lemma Book.restrict (h : Book G S r) (a : T ⊆ S) : Book G T r := by
  intro x i y j e
  refine lt_of_le_of_lt (card_le_card ?_) (h (a i) (a j) e)
  simp only [near]
  exact inter_subset_inter (filter_subset_filter _ a) (filter_subset_filter _ a)

theorem lost_on_edge (h : Book G S r) (i : x ∈ S) (j : y ∈ near G S x) :
    excess r (deg G S y) ≤ (#((near Gᶜ S x).filter fun z => ¬Gᶜ.Adj z y):ℝ) := by
  let D := (near Gᶜ S x).filter fun z => ¬Gᶜ.Adj z y
  let C := near G S x ∩ near G S y
  have a : (near G S y).erase x ⊆ D ∪ C := by
    intro z u
    obtain ⟨e,l⟩ := mem_erase.mp u
    have p := mem_near.mp l
    refine mem_union.mpr ?_
    by_cases q : G.Adj x z
    · exact Or.inr (mem_inter.mpr ⟨mem_near.mpr ⟨p.1,q⟩,l⟩)
    exact Or.inl (mem_filter.mpr ⟨mem_near.mpr ⟨p.1,e.symm,q⟩,fun t => t.2 p.2.symm⟩)
  have b := (card_le_card a).trans (card_union_le D C)
  have c := card_erase_add_one (backward i j)
  have d : #C < r := h i (mem_near.mp j).1 (mem_near.mp j).2
  change ((↑(#(near G S y)-r:ℕ)):ℝ) ≤ #D
  exact Nat.cast_le.mpr (by omega)
#print axioms Book.restrict
#print axioms lost_on_edge
end Bounds159.Weight
