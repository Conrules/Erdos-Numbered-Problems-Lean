import ErdosGraph3.TriangleGapsBase

/-!
# A finite weighted average of the gaps

Partial summation with the shifted logarithm gives an
upper bound of two for the average normalized gap over
the indices 2 through n.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

lemma single (p : 2 ≤ k) : cost k ≤ level k := by
  have t : gap k ≤ R 3 (k+1) := sub_le_self _ (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right t (L_pos p).le)
    (Nat.cast_nonneg _)

lemma amortize (p : 2 ≤ k) : cost (k+1) + level k ≤ level (k+1) + 1 := by
  have q : 0 < k := by omega
  have a : level k * k = R 3 (k+1) * L k := div_mul_cancel₀ _ (by positivity)
  have b := mul_le_mul_of_nonneg_left (L_mono (Nat.le_succ k))
    (show (0:ℝ) ≤ R 3 (k+1) by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ↑(k+1:ℕ) by positivity)
  rw [cost,gap,add_mul,add_mul,div_mul_cancel₀ _ (by positivity),
    show level (k+1) * ↑(k+1:ℕ) = R 3 (k+1+1) * L (k+1) from
      div_mul_cancel₀ _ (by positivity),Nat.cast_add,Nat.cast_one]
  linarith only [a,b,level_le p]

lemma initial (p : 2 ≤ n) :
    ∑ k ∈ Icc 2 n, cost k ≤ level n + (n:ℝ) - 2 := by
  induction n, p using Nat.le_induction with
  | base => simpa using single (k := 2) le_rfl
  | succ n p ih =>
    have w : Icc 2 (n+1) = insert (n+1) (Icc 2 n) := by
      ext z
      simp only [mem_Icc,mem_insert]
      omega
    rw [w,sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    linarith only [ih,amortize p]

theorem weighted (p : 2 ≤ n) : ∑ k ∈ Icc 2 n, cost k ≤ 2*(n:ℝ)-2 := by
  linarith only [initial p,level_le p]

#print axioms single
#print axioms amortize
#print axioms initial
#print axioms weighted
end Bounds544
