import ErdosGraph3.InducedMetricSuppress

/-!
# A triangle indexed by its vertices

Each two-element subset of three vertices is obtained by deleting
its opposite vertex. This parametrization will control the transformed weights.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

/-- The three edges of a triangle, indexed by their opposite vertices. -/
def triangle (T : Finset V) := T.image (fun x => T.erase x)

lemma opposite_inj (T : Finset V) : Set.InjOn (fun x => T.erase x) T := by
  intro x i y j h
  change T.erase x = T.erase y at h
  by_contra q
  have b : x ∈ T.erase y := mem_erase.mpr ⟨q,i⟩
  rw [←h] at b
  exact notMem_erase _ _ b

lemma tri_card (T : Finset V) : #(triangle T) = #T :=
  card_image_of_injOn (opposite_inj T)

lemma opposite (c : #T = 3) (i : S ⊆ T) (b : #S = 2) :
    ∃ y ∈ T, S = T.erase y := by
  have a : ¬T ⊆ S := fun v => by have := card_le_card v; omega
  obtain ⟨y,j,t⟩ := not_subset.mp a
  exact ⟨y,j,eq_of_subset_of_card_le
    (fun _ q => mem_erase.mpr ⟨fun u => t (u ▸ q),i q⟩)
    (by have := card_erase_add_one j; omega)⟩

lemma tri_dense (c : #T = 3) : Dense (triangle T) 0 := by
  have l : nodes (triangle T) ⊆ T := by
    apply nodes_small.mpr
    intro e j
    obtain ⟨_,_,rfl⟩ := mem_image.mp j
    exact erase_subset _ _
  have := card_le_card l
  rw [Cycles.Dense,tri_card]
  exact ⟨card_pos.mp (by rw [tri_card]; omega),by omega⟩

lemma tri_sum (w : Finset V → ℕ) (T : Finset V) :
    mass w (triangle T) = ∑ y ∈ T, w (T.erase y) :=
  sum_image (opposite_inj _)

#print axioms tri_card
#print axioms opposite
#print axioms tri_dense
#print axioms tri_sum
end Bounds614.Metric
