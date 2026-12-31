import ErdosGraph3.ShadowUniformSystem

/-!
# Counting the covered ordered pairs of a linear family

The off-diagonal squares of the edges are disjoint.
Each contributes r(r−1) cells to the shadow matrix.
-/

noncomputable section
namespace Bounds1178.Blocks
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)} {h n : ℕ}
  {e f g j D : Finset V} {i x y z u v w : V} {ε : ℝ}

lemma disjoint_cells (a : Shape H h) (k : Linear H h) :
    (H : Set (Finset V)).PairwiseDisjoint offDiag := by
  intro e p f q d
  refine disjoint_left.mpr ?_
  rintro ⟨x,y⟩ u v
  obtain ⟨s,t,l⟩ := mem_offDiag.mp u
  obtain ⟨m,r,_⟩ := mem_offDiag.mp v
  exact d (k.unique a p q s t m r l)

variable [Fintype V]

lemma covered_pairs (H : Finset (Finset V)) :
    cells (graph H).Adj univ univ = H.biUnion offDiag := by
  ext ⟨x,y⟩
  simp only [mem_cells,mem_univ,true_and,mem_biUnion,mem_offDiag]
  change x ≠ y ∧ (∃ e ∈ H, x ∈ e ∧ y ∈ e) ↔ ∃ e ∈ H, x ∈ e ∧ y ∈ e ∧ x ≠ y
  grind

theorem count (a : Shape H h) (k : Linear H h) :
    #(cells (graph H).Adj univ univ) = (h+2)*(h+1)*#H := by
  rw [covered_pairs,card_biUnion (disjoint_cells a k)]
  have m (e : Finset V) (p : e ∈ H) : #e.offDiag = (h+2)*(h+1) := by
    rw [offDiag_card,a.size p,show h+2 = h+1+1 by omega]
    rw [Nat.mul_succ,Nat.add_sub_cancel]
  rw [sum_congr rfl m]
  simp [mul_comm]

theorem weight_eq (a : Shape H h) (k : Linear H h) :
    weight (graph H).Adj univ univ = ((h:ℝ)+2)*(h+1)*#H := by
  rw [weight,count a k]
  push_cast
  rfl

#print axioms disjoint_cells
#print axioms covered_pairs
#print axioms count
#print axioms weight_eq
end Bounds1178.Blocks
