import ErdosGraph3.CubeSecantFour

/-!
# A sixth-order remainder in the small-excess bound

Introduce the scaled reciprocal t = 1/(sx). The difference
between the cubic polynomial and a mesh quadratic is exactly
(t−3)²x³/2. This controls the interpolation error away from
the maximum.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Secant

open Bounds86.Chroma Bounds86.Shape Bounds86.Mosaic

variable {h n r : ℕ} {s x y z a b u v : ℝ}

theorem control (h : u ≤ 4) :
    (11/8)*u^3 ≤ 40+256*(u-3)^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (u-3)),
    sq_nonneg (16*(u-3)-5/4),sq_nonneg (u-3)]

theorem adjust (hs : 4 ≤ s) (p : 0 < x) (l : 1/4 < s*x) (b : x ≤ 1/8) :
    curve s x + (2+3/s)*x^3/(2*s^3) ≤ 2*x^2+(9/2)*x^3+40*x^6 := by
  have sp : 0 < s := by linarith only [hs]
  let u := 1/(s*x)
  have hu : u ≤ 4 := (div_le_iff₀ (by positivity : 0 < s*x)).mpr (by linarith only [l])
  have e : 2+3/s ≤ 11/4 := by
    have g := (div_le_iff₀ sp).mpr (show (3:ℝ) ≤ 3/4*s by linarith only [hs])
    linarith only [g]
  have a : curve s x = 2*x^2+(9/2)*x^3-(u-3)^2*x^3/2 := by
    unfold curve u
    field_simp
    ring
  have j : (2+3/s)*x^3/(2*s^3) = ((2+3/s)/2)*u^3*x^6 := by
    unfold u
    field_simp
  have v : 0 < u := by unfold u; positivity
  have m := mul_le_mul_of_nonneg_right e (show 0 ≤ u^3*x^6 by positivity)
  have g := mul_le_mul_of_nonneg_right (control hu) (pow_nonneg p.le 6)
  have c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le b 3)
    (show 0 ≤ (u-3)^2*x^3 by positivity)
  rw [a,j]
  linarith only [m,g,c]

theorem tail (p : 0 ≤ x) (b : x ≤ 1/8) :
    profile (1/2+x) ≤ 2*x^2+(9/2)*x^3+40*x^6 := by
  rcases p.eq_or_lt with rfl|p
  · rw [add_zero,Critical.at_half]
    norm_num
  obtain ⟨r,l,u⟩ := pick_level p (by linarith only [b])
  have g : 2 < (2:ℝ)^r := by
    linarith only [l,mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2^r by positivity)]
  have z : 4 ≤ (2:ℝ)^r := by
    have e : 2 ≤ r := by
      by_contra! t
      rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> norm_num at g
    exact (show (4:ℝ) = 2^2 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) e)
  exact (full_band (r := r) p rfl l u).trans (adjust z p l b)

end Secant

#print axioms Secant.control
#print axioms Secant.adjust
#print axioms Secant.tail
end Bounds86
