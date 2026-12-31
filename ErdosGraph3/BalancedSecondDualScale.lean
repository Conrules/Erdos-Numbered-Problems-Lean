import ErdosGraph3.BalancedSecondCentre

/-!
# Normalization of the transposed estimate

The error from the rectangular bound has one spare factor
of 1/x. Its remaining power is bounded using the same weight
as the high moment.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma dual_scale (p : 0 < x) (w : k+1 = r+t*2) (a y : ℝ) :
    ((y^t+r)*a+t*y^k)/(x^r*(x^t)^2) =
      ((y/x)^t+r/x^t)*(a/(x^r*x^t)) + t/x*(y/x)^k := by
  rw [add_div,div_pow,div_pow]
  congr 1
  · field_simp
  · rw [← pow_mul,← pow_add,← w,pow_succ]
    field_simp

lemma normalized_dual (f : Free P R C (t+1) r) (z : 3 ≤ r) (p : 0 < x)
    (v : 0 ≤ y) (s : (#C:ℝ) = y^(t+1)) :
    moment P R C x r t 2 ≤
      ((y/x)^t+r/x^t)*density x r (t+1) (entries P R C) +
        t/x*(y/x)^(2*(t+1)+(r-3)) := by
  rw [moment_eq,density,Nat.add_sub_cancel,← dual_scale p (by omega)]
  exact div_le_div_of_nonneg_right (dual f z v s) (by positivity)

lemma second_scale (y : ℝ) (t : ℕ) :
    (y^t)^2 ≤ ((t:ℝ)*(y^(t+1))^2 + 1)/(t+1:ℝ) := by
  have b := reverse (sq_nonneg y) zero_le_one (show 1 ≤ t+1 by omega)
  rw [Nat.add_sub_cancel,Nat.cast_succ,one_pow,← pow_mul,← pow_mul,
    mul_comm 2 t,mul_comm 2 (t+1),pow_mul,pow_mul] at b
  rw [le_div_iff₀ (by positivity)]
  linarith only [b]

lemma error_exponent (z : 3 ≤ r) (t : ℕ) : 2*(t+1)+(r-3) ≤ (t+1)*r := by
  have := Nat.mul_le_mul_left t z
  rw [add_mul,one_mul]
  omega

#print axioms dual_scale
#print axioms normalized_dual
#print axioms second_scale
#print axioms error_exponent
end Bounds714.Second
