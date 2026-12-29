import ErdosGraph3.SevenCubeQuadratic

/-!
# Extracting the leading constant

Set z = n^(1/4). The inequality is quadratic in the edge count.
Keep the main term n√n/√2 separate from the fourth-root error.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

lemma square_part {z : ℝ} (hz : 1 ≤ z) :
    (4*z+4)*(z^4)^3 ≤ 8*z*(Real.sqrt 2/2*z^6+z^5/2)^2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have p : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have q : 0 ≤ z := by linarith
  linarith only [congrArg (fun r : ℝ => 2*z^13*r) h,
    mul_le_mul_of_nonneg_left p (show 0 ≤ z^12 by positivity),
    show 0 ≤ z^11 by positivity]

lemma error_part {z : ℝ} (hz : 1 ≤ z) :
    4*z^2+20*z+16 ≤ 8*z*((z+9)/2) := by nlinarith

lemma extract {z e : ℝ} (hz : 1 ≤ z) (h : 8*z*e^2 ≤ (4*z+4)*(z^4)^3 +
    (4*z^2+20*z+16)*z^4*e) :
    e ≤ Real.sqrt 2/2*z^4*z^2 + (z+9/2)*z^4 := by
  let A := Real.sqrt 2/2*z^6+z^5/2
  let B := (z+9)/2*z^4
  have p : 0 < z := by linarith
  have a : 0 ≤ A := by unfold A; positivity
  have b : 0 ≤ B := by unfold B; positivity
  suffices e ≤ A+B by unfold A B at this; linarith
  by_contra! bad
  have ep : 0 < e := by linarith
  have g : A^2 < e*(e-B) := by nlinarith [mul_lt_mul_of_pos_left bad ep]
  have l : 8*z*A^2 < 8*z*(e*(e-B)) :=
    mul_lt_mul_of_pos_left g (by positivity)
  have t := mul_le_mul_of_nonneg_right (error_part hz) (show 0 ≤ z^4*e by positivity)
  unfold A B at l
  linarith only [h,l,t,square_part hz]

lemma fourth_root {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Real.sqrt (Real.sqrt n) ∧
    Real.sqrt (Real.sqrt n)^2 = Real.sqrt n ∧ Real.sqrt (Real.sqrt n)^4 = n := by
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt u
  have b := Real.sq_sqrt (Real.sqrt_nonneg (n:ℝ))
  exact ⟨by simpa using Real.sqrt_le_sqrt a,b,by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,b,Real.sq_sqrt (by positivity)]⟩

#print axioms extract
#print axioms fourth_root
end Bounds766.Seven
