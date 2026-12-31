import ErdosGraph3.BalancedSecondForward

/-!
# The estimate for the mean of the local densities

In normalized coordinates the column square estimate costs
one term proportional to the density divided by x^(r−1).
For r ≥ 3 the high moment suffices to control it.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma scale_forward (u : 0 < x) (g : 1 ≤ r) (h : 1 ≤ t)
    (z : 2*x^(r-1)*a - b*(x^(r-1))^2 ≤ c+a) :
    2*(a/(x^r*x^t))-b/x^(t+1) ≤
      c/(x^r*(x^r*x^(t-1))) + a/(x^r*x^t)/x^(r-1) := by
  have i : x^r = x^(r-1)*x := by rw [← pow_succ,Nat.sub_add_cancel g]
  have j : x^t = x^(t-1)*x := by rw [← pow_succ,Nat.sub_add_cancel h]
  rw [pow_succ x t,i,j]
  field_simp
  linarith only [z]

theorem local_lower (f : Free P R C (t+1) r) (z : 3 ≤ r)
    (p : 1 ≤ t) (h : t ≤ r) (u : 1 ≤ x) (d : (#R:ℝ) ≤ x^r) :
    x*(density x r (t+1) (entries P R C)-width x (t+1) #C) ≤
      x*(localMean P R C x r t-density x r (t+1) (entries P R C)) +
      high r*weight r (width x (t+1) #C)/x := by
  have b := mean_bound f h (by omega) u d
  have i : 0 < x := by linarith
  have s := scale_forward i (by omega : 1 ≤ r) p (forward P R C (x^(r-1)))
  rw [← local_eq P R C x r t] at s
  let a := density x r (t+1) (entries P R C)
  have j : 0 ≤ a := by unfold a density; positivity
  have e : 2*a-width x (t+1) #C ≤ localMean P R C x r t + a/x^(r-1) := s
  have l := div_le_div_of_nonneg_left j (by positivity : 0 < x^2)
    (pow_le_pow_right₀ u (by omega : 2 ≤ r-1))
  have w : x*(a/x^(r-1)) ≤ high r*weight r (width x (t+1) #C)/x := by
    refine (mul_le_mul_of_nonneg_left l i.le).trans ?_
    rw [show x*(a/x^2) = a/x by field_simp]
    exact div_le_div_of_nonneg_right b i.le
  change x*(a-_) ≤ x*(_-a)+_
  linarith only [w,mul_le_mul_of_nonneg_left e i.le]

#print axioms scale_forward
#print axioms local_lower
end Bounds714.Second
