import ErdosGraph3.BalancedSecondPowers

/-!
# Keeping the first correction in the falling factorial

The coefficient of degree r−1 is −r(r−1)/2. The lower
bound by these first two terms also holds for all the small
nonnegative integers where the falling factorial vanishes.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

def half (r : ℕ) : ℝ := ((r:ℝ)-1)/2

lemma half_nonneg (h : 1 ≤ r) : 0 ≤ half r := by
  have v : (1:ℝ) ≤ r := by exact_mod_cast h
  unfold half
  linarith

lemma half_le (r : ℕ) : half r ≤ r := by
  unfold half
  linarith [Nat.cast_nonneg (α := ℝ) r]

lemma desc_next (n r : ℕ) :
    (n.descFactorial (r+1):ℝ) = ((n:ℝ)-r)*n.descFactorial r := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt r n with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_of_lt h,Nat.cast_zero,mul_zero,mul_zero]

lemma desc_upper (n r : ℕ) : (n.descFactorial r:ℝ) ≤ (n:ℝ)^r := by
  exact_mod_cast Nat.descFactorial_le_pow n r

lemma desc_lower (n : ℕ) (h : 1 ≤ r) :
    (n:ℝ)^r ≤ (n.descFactorial r:ℝ) + r*half r*(n:ℝ)^(r-1) := by
  induction r, h using Nat.le_induction with
  | base => simp [half]
  | succ r w ih =>
    have i := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg n)
    rw [mul_add,← pow_succ',mul_left_comm (n:ℝ) ((r:ℝ)*half r),
      ← pow_succ',Nat.sub_add_cancel w] at i
    rw [desc_next,Nat.add_sub_cancel]
    unfold half at *
    rw [Nat.cast_succ]
    linarith only [i,mul_le_mul_of_nonneg_left (desc_upper n r) (Nat.cast_nonneg r)]

#print axioms half_nonneg
#print axioms half_le
#print axioms desc_next
#print axioms desc_lower
end Bounds714.Second
