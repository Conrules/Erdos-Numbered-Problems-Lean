import ErdosGraph3.BookDegreeBase

/-!
# Elementary lower bounds for the weights

All weights dominate 1/(d+1). The stronger rational bound
2/(d+r+2) is exact at the first two transition indices.
It will give convexity without any asymptotic estimates.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

lemma slope_step (r n : ℕ) :
    den r (n+1)*slope r (n+1) = (n+2:ℝ)*f r n - 1 := by
  have a := step r (n+1)
  rw [Nat.add_sub_cancel,den,Nat.cast_add,Nat.cast_one] at a
  rw [slope,Nat.add_sub_cancel,den,Nat.cast_add,Nat.cast_one]
  linarith only [a]

lemma unit (r d : ℕ) : 1 ≤ (d+1:ℝ)*f r d := by
  induction d with
  | zero => simp [f]
  | succ n ih =>
    have t : 0 ≤ slope r (n+1) := by
      apply nonneg_of_mul_nonneg_right _ (den_pos r (n+1))
      rw [slope_step]
      linarith only [positive r n,ih]
    exact (balance r (n+1)).symm.le.trans (sub_le_self _
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (excess_nonneg _ _)) t))

lemma slope_nonneg (r n : ℕ) : 0 ≤ slope r n := by
  cases n with
  | zero => simp [slope]
  | succ n =>
    apply nonneg_of_mul_nonneg_right _ (den_pos r (n+1))
    rw [slope_step]
    linarith only [positive r n,unit r n]

theorem decreasing (r : ℕ) : Antitone (f r) := by
  apply antitone_nat_of_succ_le
  intro n
  simpa [slope] using slope_nonneg r (n+1)

theorem floor (r d : ℕ) : 2 ≤ (d+r+2:ℝ)*f r d := by
  induction d with
  | zero => simp [f]
  | succ n ih =>
    rcases le_or_gt (n+1) r with t|t
    · have b : (↑(n+1:ℕ):ℝ) ≤ r := by exact_mod_cast t
      linarith only [unit r (n+1),mul_le_mul_of_nonneg_right b (positive r (n+1)).le]
    have p : r ≤ n := by omega
    have c := step r (n+1)
    rw [den,excess_eq t.le,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at c
    apply le_of_mul_le_mul_left _
      (show 0 < (n+r+2:ℝ)*den r (n+1) from mul_pos (by positivity) (den_pos _ _))
    rw [den,excess_eq t.le,Nat.cast_add,Nat.cast_one]
    have l : 0 ≤ (n:ℝ)-r := sub_nonneg.mpr (by exact_mod_cast p)
    have a : 0 ≤ n+1-(r:ℝ) := by linarith only [l]
    have b := mul_nonneg a l
    linear_combination -(n+r+2:ℝ)*(n+r+3)*c + (n+r+3:ℝ)*(n+1)*(n+1-r)*ih + b

#print axioms slope_step
#print axioms unit
#print axioms slope_nonneg
#print axioms decreasing
#print axioms floor
end Bounds159.Weight
