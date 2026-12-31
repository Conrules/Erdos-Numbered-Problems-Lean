import ErdosGraph3.ConfigVolumeGrid

/-!
# A dense construction beyond the product bound

Any v selected points meet the parts in sizes with sum at
most v. When s exceeds the product bound, take the complete
r-partite family with q points per part for any rq ≤ n.
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {ι : Fin r × Fin q ↪ V} {D : Fin r → Finset (Fin q)} {U : Finset V}

def cells (ι : Fin r × Fin q ↪ V) (U : Finset V) (i : Fin r) :=
  univ.filter (fun j => ι (i,j) ∈ U)

lemma allotted (ι : Fin r × Fin q ↪ V) (U : Finset V) :
    ∑ i, #(cells ι U i) ≤ #U := by
  rw [← region_size ι]
  apply card_le_card
  intro x m
  obtain ⟨i,_,b⟩ := mem_biUnion.mp m
  obtain ⟨j,u,rfl⟩ := mem_image.mp b
  exact (mem_filter.mp u).2

lemma local_subset (ι : Fin r × Fin q ↪ V) (D : Fin r → Finset (Fin q)) (U : Finset V) :
    (grid ι D).filter (· ⊆ U) ⊆ grid ι (cells ι U) := by
  intro e m
  obtain ⟨y,i⟩ := mem_filter.mp m
  obtain ⟨z,_,rfl⟩ := mem_image.mp y
  refine mem_image.mpr ⟨z,Fintype.mem_piFinset.mpr (fun j => ?_),rfl⟩
  exact mem_filter.mpr ⟨mem_univ _,i (mem_image_of_mem _ (mem_univ j))⟩

theorem capacity (p : 0 < r) (ι : Fin r × Fin q ↪ V)
    (D : Fin r → Finset (Fin q)) (U : Finset V) :
    #((grid ι D).filter (· ⊆ U)) ≤ volume r #U := by
  refine (card_le_card (local_subset ι D U)).trans ?_
  rw [grid_size]
  exact upper p _ (allotted ι U)

theorem dense_lower (p : 0 < r) (j : volume r v < s) (h : r*q ≤ n) :
    q^r ≤ ex n r v s := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r × Fin q) ≤ Fintype.card (Fin n) by simpa using h)
  let D := fun _ : Fin r => (univ : Finset (Fin q))
  have w : ¬Contains (grid ι D) v s := by
    rintro ⟨U,rfl,k⟩
    exact j.not_ge (k.trans (capacity p ι D U))
  have a := le_ex_of_not (uniform_grid ι D) w
  simpa only [D,grid_size,card_univ,Fintype.card_fin,prod_const] using a

#print axioms allotted
#print axioms local_subset
#print axioms capacity
#print axioms dense_lower
end Bounds1157.Volume
