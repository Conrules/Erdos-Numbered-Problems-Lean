import ErdosGraph3.ConfigVolumeShape
import Mathlib.Data.Fintype.BigOperators

/-!
# Subfamilies of a complete r-partite hypergraph

Choose an arbitrary subset of each part. The union size is
the sum of the selected sizes, and the number of available
transversals is their product.
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {ι : Fin r × Fin q ↪ V} {D : Fin r → Finset (Fin q)} {U : Finset V}

def block (ι : Fin r × Fin q ↪ V) (D : Fin r → Finset (Fin q)) (i : Fin r) :=
  (D i).image (fun j => ι (i,j))

def region (ι : Fin r × Fin q ↪ V) (D : Fin r → Finset (Fin q)) :=
  univ.biUnion (block ι D)

def grid (ι : Fin r × Fin q ↪ V) (D : Fin r → Finset (Fin q)) :=
  (Fintype.piFinset D).image (transversal ι)

lemma region_size (ι : Fin r × Fin q ↪ V) (D : Fin r → Finset (Fin q)) :
    #(region ι D) = ∑ i, #(D i) := by
  have p : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (block ι D) := by
    intro i _ j _ h
    refine Finset.disjoint_left.mpr ?_
    intro z l k
    obtain ⟨u,_,rfl⟩ := mem_image.mp l
    obtain ⟨w,_,e⟩ := mem_image.mp k
    exact h (Prod.mk.inj (ι.injective e.symm)).1
  rw [region,card_biUnion p]
  exact sum_congr rfl (fun i _ => card_image_of_injective _ (fun _ _ e =>
    (Prod.mk.inj (ι.injective e)).2))

lemma grid_size (ι : Fin r × Fin q ↪ V) (D : Fin r → Finset (Fin q)) :
    #(grid ι D) = ∏ i, #(D i) := by
  rw [grid,card_image_of_injective _ (distinct ι),Fintype.card_piFinset]

lemma support (m : e ∈ grid ι D) : e ⊆ region ι D := by
  obtain ⟨z,h,rfl⟩ := mem_image.mp m
  intro x i
  obtain ⟨j,_,rfl⟩ := mem_image.mp i
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨z j,Fintype.mem_piFinset.mp h j,rfl⟩⟩

theorem uniform_grid (ι : Fin r × Fin q ↪ V) (D : Fin r → Finset (Fin q)) :
    Uniform (grid ι D) r := by
  intro e m
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  rw [transversal,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (ι.injective h)).1),
    card_univ,Fintype.card_fin]

#print axioms region_size
#print axioms grid_size
#print axioms support
#print axioms uniform_grid
end Bounds1157.Volume
