import ErdosGraph3.SizeProfile

/-!
# Eliminating the red degrees for a general target

Write k for a cap with kN ≤ 6Dm. At the chosen scale m ≤ y⁸(1 + log y),
the first occupancy inequality forces N ≤ 5y⁴D. The square moment now gives
L ≤ 8y². The second occupancy inequality cancels D and bounds N by 228y¹⁰.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

open Real

variable {n m d l y k : ℝ}

lemma budget (hd : 0 ≤ d) (bound : k*n ≤ 6*d*m)
    (cost : m ≤ y^8 * (1 + log y)) : k*n ≤ 6*d*y^8 * (1 + log y) := by
  linarith only [bound,mul_le_mul_of_nonneg_left cost hd]

lemma fee (hy : 1 ≤ y) (hd : 0 ≤ d) (hk : 2 ≤ k) (big : 240*y^10 ≤ n)
    (b : k*n ≤ 6*d*y^8 * (1 + log y)) : y * (2 + k) + 2*d ≤ 41/20*d := by
  have p : 0 < y := by linarith
  have e : y*k ≤ d / 40 := by
    apply le_of_mul_le_mul_left _ (pow_pos p 9)
    have f := log_le_sub_one_of_pos p
    linarith only [mul_le_mul_of_nonneg_left big (by linarith : 0 ≤ k),b,
      mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ d*y^8)]
  linarith [mul_le_mul_of_nonneg_left hk p.le]

lemma first_product (hy : 1 ≤ y) (hn : 0 < n) (hd : 0 ≤ d) (hk : 2 ≤ k)
    (big : 240*y^10 ≤ n) (b : k*n ≤ 6*d*y^8 * (1 + log y))
    (a : (1 + log y)*n ≤ 2*k * (y * (2 + k) + 2*d)) :
    n ≤ 5*y^4*d := by
  have p : 0 < y := by linarith
  have kp : 0 ≤ k := by linarith
  have lp : 0 < 1 + log y := by linarith [log_nonneg hy]
  have r : n^2 ≤ (5*y^4*d)^2 := by
    apply le_of_mul_le_mul_left _ lp
    have z := fee hy hd hk big b
    have q : (1 + log y)*n ≤ 2*k * (41/20*d) :=
      a.trans (mul_le_mul_of_nonneg_left z (by positivity))
    linarith only [mul_le_mul_of_nonneg_right q hn.le,
      mul_le_mul_of_nonneg_right b hd,show 0 ≤ d^2*y^8*(1 + log y) by positivity]
  nlinarith only [r,show 0 ≤ 5*y^4*d by positivity]

lemma product_impossible (hy : 1 ≤ y) (hn : 0 < n) (hd : 0 ≤ d) (hk : 2 ≤ k)
    (big : 240*y^10 ≤ n) (b : k*n ≤ 6*d*y^8 * (1 + log y))
    (a : (1 + log y)*n ≤ 2*k * (y * (2 + k) + 2*d))
    (hl : 0 ≤ l) (c : d*l^2 ≤ 12*n)
    (s : (1 + log y)*d ≤ 2*k*(3*y + 2*l)) : False := by
  have p : 0 < y := by linarith
  have lp : 0 < 1 + log y := by linarith [log_nonneg hy]
  have r := first_product hy hn hd hk big b a
  have dp : 0 < d := by
    apply pos_of_mul_pos_right (hn.trans_le r)
    positivity
  have sq : l^2 ≤ 60*y^4 := by
    apply le_of_mul_le_mul_left _ dp
    linarith only [c,r]
  have small : l ≤ 8*y^2 := by nlinarith [pow_pos p 4]
  have f : n ≤ 12*y^8 * (3*y + 2*l) := by
    apply le_of_mul_le_mul_left _ (mul_pos lp dp)
    linarith only [mul_le_mul_of_nonneg_right s hn.le,
      mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 3*y+2*l)]
  have e : 3*y + 2*l ≤ 19*y^2 := by nlinarith
  linarith only [big,f,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ y^8),pow_pos p 10]

#print axioms first_product
#print axioms product_impossible
end Bounds567
