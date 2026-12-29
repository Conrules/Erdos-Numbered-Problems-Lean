import ErdosGraph3.JoinThetaRecover

/-!
# Main constant and two explicit error terms

Take the positive fifteenth root of the coefficient K
and the nonnegative fifteenth root of the order n. The
three powers of n in the resulting estimate are 8/5,
22/15 and 7/5.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {n m K D R T P Q : ℕ}

lemma Moments.roots (h : Moments n m K D R T P Q) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (u : x^15 = n) (v : y^15 = K) :
    (m:ℝ) ≤ y^3*x^24 + 4*y^4*x^22 + ((D:ℝ)/y^3)*x^21 := by
  apply h.bound (by positivity) (by positivity) (by positivity)
  · rw [← u,← v]
    exact le_of_eq (by ring)
  · rw [← u,← v]
    exact le_of_eq (by ring)
  rw [← u]
  apply le_of_eq
  field_simp

lemma reduce_power (a : ℕ) (b : ℕ) :
    ((a:ℝ)^((15:ℝ)⁻¹))^b = (a:ℝ)^((b:ℝ)/15) := by
  rw [← Real.rpow_mul_natCast (by positivity),div_eq_inv_mul]

theorem Moments.explicit (h : Moments n m K D R T P Q) (hk : 0 < K) :
    (m:ℝ) ≤ (K:ℝ)^((1:ℝ)/5)*(n:ℝ)^((8:ℝ)/5) +
      4*(K:ℝ)^((4:ℝ)/15)*(n:ℝ)^((22:ℝ)/15) +
      ((D:ℝ)/(K:ℝ)^((1:ℝ)/5))*(n:ℝ)^((7:ℝ)/5) := by
  have q := h.roots (x := (n:ℝ)^((15:ℝ)⁻¹)) (y := (K:ℝ)^((15:ℝ)⁻¹))
    (by positivity) (by positivity)
    (by simpa using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) n) (by decide : 15 ≠ 0))
    (by simpa using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) K) (by decide : 15 ≠ 0))
  simp only [reduce_power] at q
  norm_num at q ⊢
  exact q

#print axioms Moments.roots
#print axioms Moments.explicit
end Bounds766.Join
