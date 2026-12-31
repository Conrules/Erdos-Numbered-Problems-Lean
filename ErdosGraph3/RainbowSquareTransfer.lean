import ErdosGraph3.RainbowSquareBalance

/-!
# A scalar density improvement with uniform error

Write a/N for the fraction of row labels. A bound
with denominator 1+z on the smaller rectangles yields
denominator 1+z+(a/N)(1−z)/2 here. The argument includes
rectangles of arbitrarily small area.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {a b N m v t z e δ : ℝ}

def advance (a z : ℝ) := z + a * (1-z)/2

lemma advance_range (pa : 0 ≤ a) (ha : a ≤ 1) (p : 0 ≤ z) (q : z ≤ 1) :
    0 ≤ advance a z ∧ advance a z ≤ 1 := by
  unfold advance
  have s := sub_nonneg.mpr q
  constructor
  · positivity
  nlinarith only [q,mul_le_mul_of_nonneg_right ha s]

lemma transfer (pn : 0 < N) (pa : 0 ≤ a) (ha : a ≤ N) (pm : 0 ≤ m)
    (pe : 0 ≤ e) (q : z ≤ 1) (v₂ : m^2 ≤ N*v)
    (h : (1+z)*m^2 ≤ a*(b*m - ((1-z)/2)*v + (1+z)/2*m + e*N^3)) :
    (1+advance (a/N) z)*m^2 ≤ a*b*m + N*m + e*N^4 := by
  have d : a/N * m^2 ≤ a*v := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pn]
    linarith only [mul_le_mul_of_nonneg_left v₂ pa]
  have u := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr q)
  have r := mul_le_mul_of_nonneg_right q (mul_nonneg pa pm)
  unfold advance
  linarith only [h,u,r,mul_le_mul_of_nonneg_right ha pm,
    mul_le_mul_of_nonneg_right ha (show 0 ≤ e*N^3 by positivity)]

lemma absorb (pn : 0 < N) (pa : 0 ≤ a) (pb : 0 ≤ b) (pm : 0 ≤ m)
    (pd : 0 < δ) (large : 2 ≤ δ*N) (q : t ≤ 1)
    (h : (1+t)*m^2 ≤ a*b*m + N*m + δ^2/4*N^4) :
    (1+t)*m ≤ a*b + δ*N^2 := by
  rcases le_total m (δ/2*N^2) with s|s
  · linarith only [s,mul_nonneg pa pb,mul_le_mul_of_nonneg_right q pm]
  have g : 0 < δ/2*N^2 := by positivity
  apply le_of_mul_le_mul_right _ (g.trans_le s)
  linarith only [h,mul_le_mul_of_nonneg_right large (mul_nonneg pn.le pm),
    mul_le_mul_of_nonneg_left s g.le]

#print axioms advance_range
#print axioms transfer
#print axioms absorb
end Bounds810
