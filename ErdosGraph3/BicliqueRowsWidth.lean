import ErdosGraph3.BicliqueRowsCauchy

/-!
# Feasible lengths for large sets of heavy rows

The quadratic inequality rules out lengths far from 4 r^4
once there are at least r^4 rows of large weight.
-/

noncomputable section
namespace Bounds560.Rows
open Finset Real Bounds560.Code
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ} {m n k : ℕ}

def level (r : ℝ) := r^4 - r^2/2 + 2*r

lemma scale (a : 8 ≤ r) : 0 < level r ∧ level r ≤ r^4 := by
  have h : 64 ≤ r^2 := by nlinarith
  unfold level
  constructor
  · linarith only [a,h,mul_le_mul_of_nonneg_left h (sq_nonneg r)]
  nlinarith

lemma shorter (a : 8 ≤ r) (b : r^4 ≤ u) (p : 0 ≤ t) (q : z*u = t^2)
    (h : (t-4*r^4)^2 ≤ 16*z + (4*t+16*r^4)*r^2) : 4*r^4-8*r^3 ≤ t := by
  by_contra! m
  have pr : 0 < r := by linarith
  have v : 64 ≤ r^2 := by nlinarith
  have f : t < 4*r^4 := by linarith only [m,pow_nonneg pr.le 3]
  have l : z ≤ 16*r^4 := by
    apply le_of_mul_le_mul_right _ (show 0 < u from lt_of_lt_of_le (by positivity) b)
    rw [q]
    linarith only [pow_le_pow_left₀ p f.le 2,mul_le_mul_of_nonneg_right b
      (show 0 ≤ 16*r^4 by positivity)]
  have y : (8*r^3)^2 < (4*r^4-t)^2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  linarith only [h,l,y,mul_le_mul_of_nonneg_right f.le (sq_nonneg r),
    mul_le_mul_of_nonneg_right v (pow_nonneg pr.le 4),pow_nonneg pr.le 4]

lemma longer (a : 8 ≤ r) (b : r^4 ≤ u) (q : z*u = t^2) (pz : 0 ≤ z)
    (h : (t-4*r^4)^2 ≤ 16*z + (4*t+16*r^4)*r^2) : t ≤ 5*r^4 := by
  by_contra! m
  have pr : 0 < r := by linarith
  have pt : 0 < t := lt_trans (by positivity) m
  have v : 64 ≤ r^2 := by nlinarith
  have f : 320*r^2 ≤ t := by
    linarith only [m,mul_le_mul_of_nonneg_right v (sq_nonneg r)]
  have l : 4096*z ≤ t^2 := by
    rw [←q,mul_comm (4096:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((show 4096 ≤ r^4 by linarith only [pow_le_pow_left₀ (by norm_num) v 2]).trans b) pz
  have y : (t/5)^2 < (t-4*r^4)^2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  linarith only [h,l,y,mul_le_mul_of_nonneg_right m.le (sq_nonneg r),
    mul_le_mul_of_nonneg_left f pt.le,sq_nonneg t]
#print axioms scale
#print axioms shorter
#print axioms longer
end Bounds560.Rows
