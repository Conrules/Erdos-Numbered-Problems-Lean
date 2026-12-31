import ErdosGraph3.BalancedSecondAverages

/-!
# Control of the normalized high moment

The r-th power of the width ratio is the natural error weight,
since x^r(x^t)^r=(x^(t+1))^r. This controls the weight left
after passing to a marked row.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma moment_eq (P : α → Finset β) (R : Finset α) (C : Finset β)
    (x : ℝ) (r t k : ℕ) :
    moment P R C x r t k = (↑(∑ i ∈ R, (#(row P C i))^k):ℝ)/(x^r*(x^t)^k) := by
  simp only [moment,avg,sizes,width,div_pow,Nat.cast_sum,Nat.cast_pow]
  simp only [div_eq_mul_inv,mul_inv_rev,← Finset.sum_mul]
  ring

lemma high_bound (f : Free P R C (t+1) r) (h : t ≤ r)
    (u : 1 ≤ x) (d : (#R:ℝ) ≤ x^r) :
    moment P R C x r t r ≤ (2*(r:ℝ))^r + 2^r*(r:ℝ)*(width x (t+1) #C)^r := by
  have z : 0 < x := by linarith
  have b := (Nat.cast_le (α := ℝ)).mpr (raw_high f h)
  push_cast at b
  rw [moment_eq,width,div_pow,pow_succ' x t,mul_pow x]
  have l : (#R:ℝ) ≤ x^r*(x^t)^r := by
    refine d.trans (le_mul_of_one_le_right (by positivity) ?_)
    exact one_le_pow₀ (one_le_pow₀ u)
  rw [div_le_iff₀ (by positivity),add_mul,mul_assoc (2^r*(r:ℝ)),
    div_mul_cancel₀ _ (by positivity)]
  simp only [Nat.cast_sum,Nat.cast_pow]
  refine b.trans ?_
  linarith only [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (2*(r:ℝ))^r)]

theorem control (f : Free P R C (t+1) r) (h : t ≤ r)
    (u : 1 ≤ x) (d : (#R:ℝ) ≤ x^r) :
    1 + moment P R C x r t r ≤ high r * weight r (width x (t+1) #C) := by
  have b := high_bound f h u d
  unfold high weight
  have z : 0 < x := by linarith
  have t0 : 0 ≤ width x (t+1) #C := by unfold width; positivity
  linarith only [b,show 0 ≤ 2^r*(r:ℝ) by positivity,
    show 0 ≤ (1+(2*(r:ℝ))^r)*(width x (t+1) #C)^r by positivity]

#print axioms moment_eq
#print axioms high_bound
#print axioms control
end Bounds714.Second
