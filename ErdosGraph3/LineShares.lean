import ErdosGraph3.LineScreen

/-!
# Rational estimates for the upper bound

In the squared error, treat the remainder by a linear bound
on its cross term. Split the square of the other three terms
using weights 112/200, 87/200 and 1/200. All arithmetic is exact.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

private theorem split_square (x y : ℝ) :
    (x+y-1/1000)^2 ≤ (200/112)*x^2 + (200/87)*y^2 + 1/5000 := by
  let z := x+y-1/1000
  have a := sq_nonneg (x-(112/200)*z)
  have b := sq_nonneg (y-(87/200)*z)
  have c := sq_nonneg (-1/1000-(1/200)*z)
  unfold z at a b c
  linarith only [a,b,c]

theorem error_point {z n x r l d e : ℝ}
    (hz : -251/250 ≤ z ∧ z ≤ 1001/500)
    (he : z-1/2 = 3*p*n + x - 1/1000 + 3*p*r)
    (hx : x^2 ≤ 36*d^2+12*e^2)
    (hr : -(3/2)*l ≤ r ∧ r ≤ (3/2)*l) :
    (z-1/2)^2 ≤ ((200/112)*(3*p)^2)*n^2 +
      (200/87)*(36*d^2+12*e^2) + 1/5000 + (9*p*(188/125))*l := by
  have cov : 2*(3*p*r)*(z-1/2) ≤ (9*p*(188/125))*l := by
    have z₁ : 0 ≤ 188/125-(z-1/2) := by linarith only [hz.2]
    have z₂ : 0 ≤ 188/125+(z-1/2) := by linarith only [hz.1]
    have h₁ := mul_nonneg (sub_nonneg.mpr hr.1) z₁
    have h₂ := mul_nonneg (sub_nonneg.mpr hr.2) z₂
    unfold p
    linarith only [h₁,h₂]
  have sub : (z-1/2)^2 ≤
      (3*p*n+x-1/1000)^2 + (9*p*(188/125))*l := by
    rw [he] at cov ⊢
    have sr := sq_nonneg (3*p*r)
    unfold p at cov sr ⊢
    linarith only [cov,sr]
  have out := split_square (3*p*n) x
  unfold p at sub out ⊢
  linarith only [out,hx,sub]

theorem upper_numerical {δ q s f a b v : ℝ}
    (eq : δ = p-s) (hq : 0 ≤ q) (hg : q + (1/2)*δ ≤ 1/1000)
    (hf : f ≤ (9/2)*(1/1000-q))
    (ha : a ≤ (p^2/4)*δ) (hb : b ≤ (p^2/4)*δ)
    (hv : p*v ≤ ((200/112)*(3*p)^2)*f + (200/87)*(36*a+12*b) +
       (1/5000)*s + (9*p*(188/125))*q + (188/125)^2*δ) :
    v ≤ 113/2000 := by
  unfold p at eq ha hb hv
  linarith only [eq,hq,hg,hf,ha,hb,hv]
#print axioms error_point
#print axioms upper_numerical
end Bounds934
