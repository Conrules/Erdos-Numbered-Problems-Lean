import ErdosGraph3.PartiteMatrixInitial

/-!
# An exact square identity and a quadratic bound

With one row marked, count all other entries on the marked
columns. After restoring its own entries, summing over marked
rows gives the sum of squares of column sizes.
-/

noncomputable section
namespace Bounds1158.Matrix
open Finset Filter
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x : ℝ}

lemma square_sum (P : α → Finset β) (R : Finset α) (C : Finset β) :
    ∑ j ∈ C, (#(col P R j))^2 =
      ∑ i ∈ R, (entries P (R.erase i) (row P C i) + #(row P C i)) := by
  rw [sum_congr rfl (g := fun i => ∑ j ∈ row P C i, #(col P R j))
    (fun _ m => slice P C m)]
  simp only [row,← filter_mem_eq_inter,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,sq]

lemma quadratic {a b : ℝ}
    (w : ∀ i ∈ R, (entries P (R.erase i) (row P C i) : ℝ) ≤ a * #(row P C i) + b) :
    (entries P R C:ℝ)^2 ≤
      (#C:ℝ) * ((a+1) * entries P R C + #R * b) := by
  have y : (entries P R C)^2 ≤ #C * ∑ j ∈ C, (#(col P R j))^2 := by
    rw [by_cols]
    simpa using sq_sum_le_card_mul_sum_sq (s := C) (f := fun j => #(col P R j))
  rw [square_sum] at y
  have z : (entries P R C:ℝ)^2 ≤
      (#C:ℝ) * ∑ i ∈ R, ((entries P (R.erase i) (row P C i) : ℝ) + #(row P C i)) := by
    exact_mod_cast y
  refine z.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ i ∈ R, ((a+1)*#(row P C i) + b) := by
      refine sum_le_sum fun i m => ?_
      linarith only [w i m]
    _ = _ := by rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,entries,Nat.cast_sum]

#print axioms square_sum
#print axioms quadratic
end Bounds1158.Matrix
