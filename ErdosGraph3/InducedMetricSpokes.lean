import ErdosGraph3.InducedMetricPieces

/-!
# Stars of unordered pairs

We will replace two incident edges by one edge, or a triangle by a star.
These facts apply to both operations.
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

def spokes (x : V) (S : Finset V) := S.image fun y => ({x,y} : Finset V)

lemma spoke_inj (x : V) : Function.Injective (fun y => ({x,y} : Finset V)) := by
  intro a b h
  change ({x,a} : Finset V) = {x,b} at h
  have u : a ∈ ({x,b} : Finset V) := by rw [←h];simp
  have v : b ∈ ({x,a} : Finset V) := by rw [h];simp
  simp only [mem_insert,mem_singleton] at u v
  grind

lemma spoke_card (x : V) (S : Finset V) : #(spokes x S) = #S :=
  card_image_of_injective _ (spoke_inj x)

lemma spoke_mem (i : y ∈ S) (x : V) : ({x,y} : Finset V) ∈ spokes x S :=
  mem_image_of_mem _ i

lemma contact (i : e ∈ spokes x S) : x ∈ e := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp i
  simp

lemma spoke_pairs (b : x ∉ S) : Pairs (spokes x S) := by
  intro e i
  obtain ⟨y,j,rfl⟩ := mem_image.mp i
  have : x ≠ y := fun h => b (h ▸ j)
  simp [this]

lemma apart_spokes (S : Finset V) (h : x ∉ nodes H) : Disjoint H (spokes x S) :=
  Finset.disjoint_left.mpr fun _ i j => h (in_nodes i (contact j))

lemma spoke_nodes (x : V) (v : S.Nonempty) : nodes (spokes x S) = insert x S := by
  ext y
  rw [mem_nodes,mem_insert]
  constructor
  · rintro ⟨e,i,h⟩
    obtain ⟨z,j,rfl⟩ := mem_image.mp i
    rcases mem_insert.mp h with l|l
    · exact Or.inl l
    exact Or.inr ((mem_singleton.mp l).symm ▸ j)
  rintro (rfl|i)
  · obtain ⟨z,j⟩ := v
    exact ⟨_,spoke_mem j _,by simp⟩
  exact ⟨_,spoke_mem i _,by simp⟩

lemma spoke_mass (w : Finset V → ℕ) (x : V) (S : Finset V) :
    mass w (spokes x S) = ∑ y ∈ S, w {x,y} :=
  sum_image (spoke_inj x).injOn

#print axioms spoke_card
#print axioms contact
#print axioms spoke_pairs
#print axioms spoke_nodes
#print axioms spoke_mass
end Bounds614.Metric
