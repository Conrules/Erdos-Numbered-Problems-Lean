import ErdosGraph3.BalancedSecondCentre

/-!
# The square identity in the original orientation

After marking a row, work on the submatrix supported on
its ones with that row removed. The total number of entries
in these submatrices is controlled by the column sizes.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

abbrev part (P : α → Finset β) (R : Finset α) (C : Finset β) (i : α) :=
  entries P (R.erase i) (row P C i)

abbrev localMean (P : α → Finset β) (R : Finset α) (C : Finset β)
    (x : ℝ) (r t : ℕ) := avg x r R (fun i => density x r t (part P R C i))

lemma forward (P : α → Finset β) (R : Finset α) (C : Finset β) (b : ℝ) :
    2*b*entries P R C - #C*b^2 ≤ (↑(∑ i ∈ R, part P R C i):ℝ)+entries P R C := by
  have w := square_sum P R C
  rw [sum_add_distrib] at w
  change _ = (∑ i ∈ R, part P R C i) + entries P R C at w
  rw [← Nat.cast_add,← w,by_cols]
  simp only [Nat.cast_sum,Nat.cast_pow]
  rw [Finset.mul_sum,sub_le_iff_le_add]
  have e := sum_le_sum (s := C) (fun j _ =>
    show 2*b*(#(col P R j):ℝ) ≤ (#(col P R j):ℝ)^2+b^2 by
      linarith only [sq_nonneg ((#(col P R j):ℝ)-b)])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at e
  exact e

lemma local_eq (P : α → Finset β) (R : Finset α) (C : Finset β)
    (x : ℝ) (r t : ℕ) :
    localMean P R C x r t =
      (↑(∑ i ∈ R, part P R C i):ℝ)/(x^r*(x^r*x^(t-1))) := by
  simp only [localMean,avg,density,Nat.cast_sum,div_eq_mul_inv,mul_inv_rev,← Finset.sum_mul]
  ring

#print axioms forward
#print axioms local_eq
end Bounds714.Second
