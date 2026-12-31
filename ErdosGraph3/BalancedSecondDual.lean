import ErdosGraph3.BalancedSecondAverages

/-!
# The square identity in the opposite orientation

Apply the earlier rectangular bound to the matrix left after
one row deletion in the transpose. This estimates the sum of
the squares of the original row sizes.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

theorem sum_squares (f : Free P R C (k+3) (t+1)) (p : 0 ≤ y)
    (s : (#R:ℝ) = y^(t+1)) :
    (↑(∑ j ∈ C, (#(col P R j))^2):ℝ) ≤
      (y^t+k+1) * entries P R C + t*y^(2*(t+1)+k) := by
  have v (i) (m : i ∈ R) :
      (↑(entries P (R.erase i) (row P C i) + #(row P C i)):ℝ) ≤
      (y^t+k+1)*#(row P C i) + t*y^((t+1)+k) := by
    have b := (f.delete m).bound (by omega) p
      ((Nat.cast_le.mpr (card_le_card (erase_subset i R))).trans s.le)
    rw [Nat.add_sub_cancel] at b
    rw [Nat.cast_add]
    linarith only [b]
  have b := sum_le_sum (s := R) v
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,s] at b
  rw [square_sum,entries,Nat.cast_sum,Nat.cast_sum]
  refine b.trans_eq ?_
  rw [show 2*(t+1)+k = (t+1)+((t+1)+k) by omega,pow_add y (t+1) (t+1+k)]
  ring

theorem dual (f : Free P R C (t+1) r) (z : 3 ≤ r) (p : 0 ≤ y)
    (s : (#C:ℝ) = y^(t+1)) :
    (↑(∑ i ∈ R, (#(row P C i))^2):ℝ) ≤
      (y^t+r) * entries P R C + t*y^(2*(t+1)+(r-3)) := by
  have a : Free (col P R) C R ((r-3)+3) (t+1) := by
    rw [Nat.sub_add_cancel z]
    exact Cubic.transpose f
  have b := sum_squares a p s
  have e : entries (col P R) C R = entries P R C := by
    rw [by_cols P R C]
    simp only [entries,Cubic.dual_row]
  have g : ∑ i ∈ R, (#(col (col P R) C i))^2 = ∑ i ∈ R, (#(row P C i))^2 :=
    sum_congr rfl fun _ m => by rw [Cubic.dual_col P C m]
  rw [e,g,Nat.cast_sub z,Nat.cast_ofNat] at b
  linarith only [b,Nat.cast_nonneg (α := ℝ) (entries P R C)]

#print axioms sum_squares
#print axioms dual
end Bounds714.Second
