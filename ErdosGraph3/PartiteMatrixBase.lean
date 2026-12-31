import ErdosGraph3.PartiteNormalize

/-!
# The rectangular problem in row notation

We follow the induction for the all-ones submatrix problem
in Nikiforov, arXiv:0903.5350, Theorem 2. The row and
column sets can have unrelated types and sizes.
-/

noncomputable section
namespace Bounds1158.Matrix
open Finset Filter
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x : ℝ}

abbrev row (P : α → Finset β) (C : Finset β) (i : α) := C ∩ P i
abbrev col (P : α → Finset β) (R : Finset α) (j : β) := R.filter (j ∈ P ·)

def entries (P : α → Finset β) (R : Finset α) (C : Finset β) :=
  ∑ i ∈ R, #(row P C i)

def Free (P : α → Finset β) (R : Finset α) (C : Finset β) (s t : ℕ) :=
  ∀ D ⊆ C, #D = t → #(R.filter (fun i => D ⊆ P i)) < s

lemma Free.delete (a : Free P R C (s+1) t) (m : i ∈ R) :
    Free P (R.erase i) (row P C i) s t := by
  intro D p b
  have y := a D (p.trans inter_subset_left) b
  have z : i ∈ R.filter (fun i => D ⊆ P i) :=
    mem_filter.mpr ⟨m,p.trans inter_subset_right⟩
  have := card_pos.mpr (show (R.filter (fun i => D ⊆ P i)).Nonempty from ⟨i,z⟩)
  rw [filter_erase,card_erase_of_mem z]
  omega

lemma by_cols (P : α → Finset β) (R : Finset α) (C : Finset β) :
    entries P R C = ∑ j ∈ C, #(col P R j) := by
  simp only [entries,row,← filter_mem_eq_inter,col]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i j => j ∈ P i)

lemma slice (P : α → Finset β) (C : Finset β) (m : i ∈ R) :
    entries P (R.erase i) (row P C i) + #(row P C i) =
      ∑ j ∈ row P C i, #(col P R j) := by
  rw [by_cols]
  conv_lhs => rhs; rw [card_eq_sum_ones]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j h => ?_
  have v : i ∈ col P R j := mem_filter.mpr ⟨m,(mem_inter.mp h).2⟩
  rw [col,filter_erase,card_erase_add_one v]

#print axioms Free.delete
#print axioms by_cols
#print axioms slice
end Bounds1158.Matrix
