import ErdosGraph3.BalancedSecondMatrix
import ErdosGraph3.BalancedGeneral

/-!
# The second term for balanced complete bipartite graphs

For r ≥ 3 the new upper estimate has coefficient (r−1)/4
at n^(2−2/r). The last term is O_r(n^(2−3/r)). This refines
the second coefficient in (3.11) of Füredi and Simonovits,
arXiv:1306.5167, in the balanced case.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

open Bounds1158

def constant (r : ℕ) := 2*cost r r

lemma constant_nonneg (r : ℕ) : 0 ≤ constant r :=
  mul_nonneg (by norm_num) (cost_pos _ _)

lemma exponent (h : k ≤ r) (p : 0 < r) (b : 0 ≤ x) (e : x^r = (n:ℝ)) :
    x^r*x^(r-k) = (n:ℝ)^((2:ℝ) - (k:ℝ)/r) := by
  rw [← e,← pow_add,← Real.rpow_natCast,← Real.rpow_natCast x r,← Real.rpow_mul b,
    Nat.cast_add,Nat.cast_sub h]
  congr 1
  have t : (0:ℝ) < r := by positivity
  field_simp
  ring

theorem box (z : 3 ≤ r) (v : 4*(r:ℝ)^2 ≤ scale n r 1) :
    2*(boxNumber n 2 r:ℝ) ≤ (n:ℝ)^((2:ℝ)-1/r) +
      half r*(n:ℝ)^((2:ℝ)-2/r) + constant r*(n:ℝ)^((2:ℝ)-3/r) := by
  have p : 0 < r := by omega
  obtain ⟨A,w,h,j⟩ := achieves n 2 p
  have y : 0 ≤ scale n r 1 := by unfold scale; positivity
  have e := root n p
  have l := square (boxes_two h) z v (by rw [e]; simp [level]) (by rw [e]; simp)
  rw [two_count w,j,Nat.cast_mul,Nat.cast_ofNat] at l
  refine l.trans_eq ?_
  rw [mul_add,mul_add,mul_left_comm (scale n r 1^r) (half r),
    mul_left_comm (scale n r 1^r) (2*cost r r),exponent (k := 1) (by omega) p y e,
    exponent (k := 2) (by omega) p y e,exponent z p y e,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_ofNat,constant]

theorem graph (z : 3 ≤ r) (v : 4*(r:ℝ)^2 ≤ scale n r 1) :
    2*(exPair n r:ℝ) ≤ (n:ℝ)^((2:ℝ)-1/r) +
      (((r:ℝ)-1)/2)*(n:ℝ)^((2:ℝ)-2/r) + constant r*(n:ℝ)^((2:ℝ)-3/r) := by
  rw [exPair,← equivalent]
  exact box z v

#print axioms constant_nonneg
#print axioms box
#print axioms graph
end Bounds714.Second
