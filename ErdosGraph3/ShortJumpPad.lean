import ErdosGraph3.ShortJumpRemoval

/-!
# Two sides of the sampling threshold

A host smaller than the desired order is padded by isolated
vertices. A larger host is thinned using the pair-density
estimate. The same inequalities apply to both square and
cubic orders.
-/

noncomputable section
namespace Bounds766.Sampling
open Finset SimpleGraph Bounds766.Growth
open scoped Classical

variable {k l n m p r a b : ℕ}

lemma sampled_density (u : 100 ≤ p) (v : 100 ≤ n) (r : ℕ)
    (w : r^2*(p-1)*n*(n-1) ≤ m*(2*p*r)*(2*p*r-1))
    (z : 0 < r) : 49*n^2 ≤ 200*p*m := by
  have q := Nat.mul_le_mul (show 99*p ≤ 100*(p-1) by omega)
    (show 99*n ≤ 100*(n-1) by omega)
  have f := w.trans (Nat.mul_le_mul_left (m*(2*p*r)) (Nat.sub_le _ 1))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 200*p*r^2)
  linarith only [f,Nat.mul_le_mul_left (r^2*n) q,Nat.zero_le (p*r^2*n^2)]

lemma padded_cube (u : 100 ≤ p) (s : 9*n ≤ 20*p^3)
    (w : p^4*(p-1) ≤ m) : n^5 ≤ 60*m^3 := by
  have g : 99*p^5 ≤ 100*m := by
    linarith only [w,Nat.mul_le_mul_left (p^4) (show 99*p ≤ 100*(p-1) by omega)]
  linarith only [Nat.pow_le_pow_left s 5,Nat.pow_le_pow_left g 3,Nat.zero_le (m^3)]

lemma sampled_cube (v : 0 < n) (s : 20*p^3 ≤ 17*n)
    (w : 49*n^2 ≤ 200*p*m) : n^5 ≤ 60*m^3 := by
  apply Nat.le_of_mul_le_mul_left _ v
  linarith only [Nat.pow_le_pow_left w 3,Nat.mul_le_mul_right (m^3) s,Nat.zero_le (n*m^3)]

lemma padded_square (u : 100 ≤ p) (s : 9*n ≤ 20*p^2)
    (w : p^2*(p-1) ≤ m) : n^3 ≤ 12*m^2 := by
  have g : 99*p^3 ≤ 100*m := by
    linarith only [w,Nat.mul_le_mul_left (p^2) (show 99*p ≤ 100*(p-1) by omega)]
  linarith only [Nat.pow_le_pow_left s 3,Nat.pow_le_pow_left g 2,Nat.zero_le (m^2)]

lemma sampled_square (v : 0 < n) (s : 20*p^2 ≤ 14*n)
    (w : 49*n^2 ≤ 200*p*m) : n^3 ≤ 12*m^2 := by
  apply Nat.le_of_mul_le_mul_left _ v
  linarith only [Nat.pow_le_pow_left w 2,Nat.mul_le_mul_right (m^2) s,Nat.zero_le (n*m^2)]

#print axioms sampled_density
#print axioms padded_cube
#print axioms sampled_cube
#print axioms padded_square
#print axioms sampled_square
end Bounds766.Sampling
