import ErdosGraph3.HyperRamseyFinite

/-!
# An explicit lower bound for triples in Erdős 564

For k at least four, (choose(k,3)-1)/(k-3) simplifies to
(k²+2)/6. Keep the half logarithm and the finite midpoint shift.
The scale here is singly exponential in k².
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

lemma triple_count (h : 3 ≤ k) :
    (k.choose 3:ℝ) = k*((k:ℝ)-1)*(k-2)/6 := by
  have b := congrArg (Nat.cast (R := ℝ)) (Nat.descFactorial_eq_factorial_mul_choose k 3)
  norm_num [Nat.descFactorial,Nat.factorial,Nat.cast_sub (by omega : 2 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ k)] at b
  linarith only [b]

theorem triples (h : 4 ≤ k) :
    ((k:ℝ)+2)/2 + (2:ℝ)^(((k:ℝ)^2+2)/6) / exp 1 *
      (k-3+log (k-3)/2+log (2*π)/2-1-log (k.choose 3)) < R 3 k := by
  have e : ((k-3:ℕ):ℝ)*(((k:ℝ)^2+2)/6) = (k.choose 3:ℝ)-1 := by
    rw [triple_count (by omega),Nat.cast_sub (by omega),Nat.cast_ofNat]
    ring
  have b := finite (by decide : 0 < 3) h e
  rw [term,Nat.cast_sub (by omega),Nat.cast_ofNat,show (k:ℝ)+3-1 = k+2 by ring] at b
  exact b

#print axioms triple_count
#print axioms triples
end Bounds562
