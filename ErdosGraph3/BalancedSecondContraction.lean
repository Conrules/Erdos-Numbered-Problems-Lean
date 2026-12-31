import ErdosGraph3.BalancedSecondDualScale

/-!
# Contraction of the quadratic coefficient

A second application of the tangent bound gives the square
moment with leading term (t A²+1)/(t+1). The linear term
in the potential will be tracked exactly using the first moment.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma dual_errors (z : 3 ≤ r) (p : 1 ≤ t) (h : t ≤ r) (u : 1 ≤ x)
    (v : 0 ≤ y) (b : 0 ≤ a) (e : a ≤ high r * weight r (y^(t+1))) :
    2 * ((r:ℝ)/x^t*a + t/x*y^(2*(t+1)+(r-3))) ≤
      error r * weight r (y^(t+1))/x := by
  have g : 0 < x := by linarith
  have w : x ≤ x^t := by simpa using pow_le_pow_right₀ u p
  have s : y^(2*(t+1)+(r-3)) ≤ weight r (y^(t+1)) := by
    rw [weight,← pow_mul]
    exact power_le v (error_exponent z t)
  have q := mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) r) g w)
    e b (by positivity)
  have l := mul_le_mul
    (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr h) g.le) s
    (by positivity) (by positivity)
  unfold error
  simp only [div_eq_mul_inv] at q l ⊢
  linarith only [q,l]

theorem second_moment (f : Free P R C (t+1) r) (z : 3 ≤ r)
    (p : 1 ≤ t) (h : t ≤ r) (u : 1 ≤ x) (d : (#R:ℝ) ≤ x^r) :
    moment P R C x r t 2 ≤
      ((t:ℝ)*(width x (t+1) #C)^2 + 1)/(t+1:ℝ) +
        error r * weight r (width x (t+1) #C)/x := by
  let y := (#C:ℝ)^((↑(t+1:ℕ):ℝ)⁻¹)
  have g : 0 < x := by linarith
  have l : 0 ≤ y := by unfold y; positivity
  have j : (#C:ℝ) = y^(t+1) :=
    (Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (Nat.succ_ne_zero _)).symm
  have a : width x (t+1) #C = (y/x)^(t+1) := by rw [width,j,div_pow]
  have b := mean_bound f h (by omega) u d
  rw [a] at b ⊢
  have m := dual_errors z p h u (div_nonneg l g.le) (by unfold density; positivity) b
  have w := normalized_dual f z g l j
  have c := centre_square P C g d t ((y/x)^t)
  linarith only [w,c,m,second_scale (y/x) t]

#print axioms dual_errors
#print axioms second_moment
end Bounds714.Second
