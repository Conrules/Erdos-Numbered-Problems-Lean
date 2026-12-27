import ErdosGraph3.RadoPairSide
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A two-draw bound for sparse halves

Write u = (D+1)t. With 0 ≤ δ < 1 the coefficient of Y in the
bound for 2Z log Z is at most

  (2(1 + log 2 - δ) + 4u) / (1 - δ²).

Unlike the single-draw argument this does not require u ≤ 1.
The small-u coefficient is minimised at the smaller root of
x² - 2(1+log 2)x + 1. We use a rational point near that root.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {A B : Finset V} {D t u δ : ℝ}

theorem pair_ratio (a : Sparse G A D) (b : Sparse G B D) (d : Disjoint A B)
    (hd : 0 ≤ D) (ht : 0 < t) (hu : (1+D)*t = u) (pd : δ ≤ 1+u) :
    (1-δ^2)*Z G (A ∪ B) t * log (Z G (A ∪ B) t) ≤
      (log (2*(1+u)) + 1+u-δ)*Y G (A ∪ B) t := by
  have i := pair_side a b d hd ht hu pd
  have j := pair_side b a d.symm hd ht hu pd
  rw [union_comm B A] at j
  rw [← mass_add G d]
  linarith only [i,j]

/-- A local estimate with separately specified leading term and error. -/
def Price (c e : ℝ) : Prop :=
  ∀ {V : Type} {G : V → V → Prop} {A B : Finset V} {D t u : ℝ},
    Sparse G A D → Sparse G B D → Disjoint A B →
    0 ≤ D → 0 < t → (1+D)*t = u →
    2 * (Z G (A ∪ B) t * log (Z G (A ∪ B) t)) ≤ (c+e*u)*Y G (A ∪ B) t

theorem pair_price {c e : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1)
    (hc : 2*(1+log 2-δ) ≤ c*(1-δ^2)) (he : 4 ≤ e*(1-δ^2)) : Price c e := by
  intro V G A B D t u a b d hd ht hu
  have up : 0 < u := hu ▸ (show 0 < (1+D)*t by positivity)
  have p : 0 < 1-δ^2 := by nlinarith
  have i := pair_ratio a b d hd ht hu (show δ ≤ 1+u by linarith)
  have l : 2*(log (2*(1+u)) + 1+u-δ) ≤ (c+e*u)*(1-δ^2) := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith only [log_le_sub_one_of_pos (show 0 < 1+u by positivity), hc,
      mul_le_mul_of_nonneg_right he up.le]
  apply le_of_mul_le_mul_left _ p
  linarith only [i, mul_le_mul_of_nonneg_right l (Y_nonneg G (A ∪ B) ht.le)]

theorem pair_numeric : Price 3.059436819 4.478461 := by
  apply pair_price (δ := 0.32685754) (by norm_num) (by norm_num)
  · linarith only [(abs_le.mp Real.log_two_near_10).2]
  · norm_num

theorem Price.test {c e y : ℝ} (p : Price c e) (a : Sparse G A D) (b : Sparse G B D)
    (d : Disjoint A B) (hd : 0 ≤ D) (ht : 0 < t) (hu : (1+D)*t = u) (hy : 0 < y) :
    (1+log y)*(t + Z G (A ∪ B) t) ≤
    (1+log y + y/t)*t + ((c+e*u)/2)*Y G (A ∪ B) t := by
  have r := p a b d hd ht hu
  have s := tangent (Z_pos G (A ∪ B) ht) hy
  linarith only [r,s,div_mul_cancel₀ y ht.ne']

#print axioms pair_ratio
#print axioms pair_numeric
end Bounds112.HardCore
