import ErdosGraph3.GapOrderRed

/-!
# Counting the long constraints

Square the count to avoid fractional exponents. The
slack from the two prescribed endpoints absorbs the
factor 8x for s ≥ 3 and x ≥ 2.
-/

noncomputable section
namespace RamseyGaps.Orders
open Finset Filter Real
open scoped Classical

variable {k l m n s t N : ℕ} {x y z r : ℝ}

lemma blue_count (p : 3 ≤ s) (q : 2 ≤ k) (a : 2 ≤ x) (l : (N:ℝ)^2 ≤ x^(s+1)) :
    (4*((N-2).choose (k-2):ℝ)*(2*x))^2 ≤ x^((s+1)*k) := by
  have r : 1 ≤ x := by linarith
  have t : 0 < x := by linarith
  have b : 8*x ≤ x^(s+1) := by
    have u := pow_le_pow_left₀ (by norm_num) a 3
    have v := mul_le_mul_of_nonneg_right u t.le
    have w : 8*x ≤ x^4 := by linarith only [v]
    exact w.trans
      (pow_le_pow_right₀ r (by omega))
  have c : (((N-2).choose (k-2):ℝ))^2 ≤ (x^(s+1))^(k-2) := by
    refine (pow_le_pow_left₀ (by positivity) (crude N (k-2)) _).trans ?_
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) l _
  rw [show 4*((N-2).choose (k-2):ℝ)*(2*x) = 8*x*((N-2).choose (k-2):ℝ) by ring,mul_pow,
    pow_mul,show (x^(s+1))^k = (x^(s+1))^2*(x^(s+1))^(k-2) by
      rw [←pow_add,Nat.add_sub_of_le q]]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) b 2) c (by positivity) (by positivity)
#print axioms blue_count
end RamseyGaps.Orders
