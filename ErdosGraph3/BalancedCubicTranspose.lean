import ErdosGraph3.BalancedCubicSlices

/-!
# Both orientations of the same rectangle

Transposition preserves avoidance with the dimensions interchanged.
Add the two marked-row estimates to cancel the squares, even for
matrices whose row and column sizes vary arbitrarily.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

theorem transpose (h : Free P R C s t) : Free (col P R) C R t s := by
  intro D d e
  by_contra! w
  obtain ⟨B,b,v⟩ := exists_subset_card_eq w
  have a := h B (b.trans (filter_subset _ _)) v
  have f : D ⊆ R.filter (fun i => B ⊆ P i) := by
    intro i m
    refine mem_filter.mpr ⟨d m,fun j z => ?_⟩
    exact (mem_filter.mp ((mem_filter.mp (b z)).2 m)).2
  exact (not_lt_of_ge (e.ge.trans (card_le_card f))) a

lemma dual_row (P : α → Finset β) (R : Finset α) (j : β) :
    row (col P R) R j = col P R j :=
  inter_eq_right.mpr (filter_subset _ _)

lemma dual_col (P : α → Finset β) (C : Finset β) (m : i ∈ R) :
    col (col P R) C i = row P C i := by
  ext x
  simp [row,col,m]

theorem rectangle (h : Free P R C 3 3) (p : 12 ≤ x)
    (s : (#R:ℝ) ≤ x^3) (t : (#C:ℝ) ≤ x^3) :
    2 * slope x * entries P R C ≤ ((#R:ℝ)+#C)*budget x := by
  have a := total h p s
  have b := total (transpose h) p t
  have e : entries (col P R) C R = entries P R C := by
    rw [by_cols P R C]
    simp only [entries,dual_row]
  have f : ∑ i ∈ R, (#(col (col P R) C i))^2 = ∑ i ∈ R, (#(row P C i))^2 :=
    sum_congr rfl fun _ m => by rw [dual_col P C m]
  simp only [f,e,dual_row] at b
  linarith only [a,b]

#print axioms transpose
#print axioms rectangle
end Bounds714.Cubic
