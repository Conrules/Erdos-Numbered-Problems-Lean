import ErdosGraph3.BalancedCubicTranspose

/-!
# Power inequalities for the second term in the Zarankiewicz bound

The first-order inequality for x^r will be used in both
directions, once at a fixed reference scale and once at an
individual row size.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma cross_power (p : 0 ≤ x) (q : 0 ≤ y) (r : ℕ) :
    x^r * (y-x) ≤ y^r * (y-x) := by
  rcases le_total x y with w|w
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p w _) (sub_nonneg.mpr w)
  · exact mul_le_mul_of_nonpos_right (pow_le_pow_left₀ q w _) (sub_nonpos.mpr w)

theorem tangent (p : 0 ≤ x) (q : 0 ≤ y) (h : 1 ≤ r) :
    r*x^(r-1)*(y-x) ≤ y^r-x^r := by
  induction r, h using Nat.le_induction with
  | base => simp
  | succ r w ih =>
    rw [Nat.add_sub_cancel,Nat.cast_succ,pow_succ y r,pow_succ x r]
    have b : x * x^(r-1) = x^r := by rw [← pow_succ',Nat.sub_add_cancel w]
    linarith only [mul_le_mul_of_nonneg_left ih p,cross_power p q r,
      congrArg (fun a => (r:ℝ)*a*(y-x)) b]

lemma reverse (p : 0 ≤ x) (q : 0 ≤ y) (h : 1 ≤ r) :
    r*y*x^(r-1) ≤ (r-1:ℝ)*x^r+y^r := by
  have b : x * x^(r-1) = x^r := by rw [← pow_succ',Nat.sub_add_cancel h]
  linarith only [tangent p q h,congrArg (fun a => (r:ℝ)*a) b]

lemma power_le (p : 0 ≤ x) (h : s ≤ r) : x^s ≤ 1+x^r := by
  rcases le_total x 1 with l|l
  · exact (pow_le_one₀ p l).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ l h).trans (le_add_of_nonneg_left zero_le_one)

#print axioms tangent
#print axioms reverse
#print axioms power_le
end Bounds714.Second
