import ErdosGraph3.CubeMinusEdgeInduce

/-!
# Absorbing weighted triangle errors at large degrees

Use X = √n and Y = √X. Once the degrees are between
7X/10 and n/1024, either the first endpoint has degree
at most 16X, or the product of the endpoint degrees
pays both for the main term and the full local error.
This avoids a bound using just the maximum degree
for the weighted sum of triangles.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

open Real
variable {d t m C E L N R : ℝ}

variable {X Y : ℝ}

lemma pay_small {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 16*X) (hx : 64 ≤ X)
    (hy : Y^2 = X) (y : 0 ≤ Y) :
    p*(3+8*√p) ≤ 520*X*Y := by
  have x : 0 < X := by linarith
  have w : 6 ≤ Y := by nlinarith
  have b : √p ≤ 4*Y := by
    nlinarith [sq_sqrt hp,sqrt_nonneg p]
  have v := mul_le_mul h (show 3+8*√p ≤ 65/2*Y by linarith) (by positivity) (by positivity)
  linarith only [v]

lemma pay_large {p q : ℝ} (h : 16*X ≤ p) (hx : 64 ≤ X)
    (a : 1024*p ≤ X^2) (b : 7*X ≤ 10*q) :
    6*X^2+p*(3+8*√p) ≤ p*q := by
  have x : 0 < X := by linarith
  have u : 0 < p := by linarith
  have c : 32*√p ≤ X := by nlinarith [sq_sqrt u.le,sqrt_nonneg p]
  have d : 3+8*√p + 3/8*X ≤ q := by linarith
  linarith only [mul_le_mul_of_nonneg_left d u.le,mul_le_mul_of_nonneg_right h x.le]

lemma pay {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : 64 ≤ X) (hy : Y^2 = X) (y : 0 ≤ Y)
    (a : 1024*p ≤ X^2) (b : 7*X ≤ 10*q) :
    6*X^2+p*(3+8*√p) ≤
      p*q + (√2*X)^3/p + (√2*X)^3/q + 520*X*Y := by
  have x : 0 < X := by linarith
  rcases le_total p (16*X) with s|l
  · have f := local_mean hp hq (show 0 ≤ √2*X by positivity)
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at f
    linarith only [f,pay_small hp.le s hx hy y]
  exact (pay_large l hx a b).trans (by
    have u : 0 ≤ (√2*X)^3/p := by positivity
    have v : 0 ≤ (√2*X)^3/q := by positivity
    have w : 0 ≤ 520*X*Y := by positivity
    linarith)

#print axioms pay_small
#print axioms pay_large
#print axioms pay
end Bounds766.EdgeCube
