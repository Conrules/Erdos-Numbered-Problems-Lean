import ErdosGraph3.SevenForkCount
import ErdosGraph3.SevenCosetBand

/-!
# A sharp ternary subsequence at seven vertices and ten edges

For all n the fixed minimum has upper coefficient √3/2. On the
orders n=3q², q=3^s, the lower estimate has this same coefficient.
Both errors are at most linear there. Bounds are given explicitly
as natural-number inequalities to avoid rounding conventions.
-/

noncomputable section
namespace Bounds766.Fork
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open Bounds766.CosetGraph
open scoped ENat
variable {n m q s : ℕ}

lemma solve_upper {z t A : ℝ} (p : 0 ≤ A) (r : 0 ≤ t)
    (h : z^2 ≤ A^2+7*t*z) : z ≤ A+7*t := by
  by_contra! bad
  have e : 0 < z := by linarith
  nlinarith [mul_lt_mul_of_pos_right bad e]

lemma upper {m n : ℕ} (h : 4*m^2 ≤ 3*n^3+14*n*m) :
    2*(m:ℝ) ≤ Real.sqrt 3*n*Real.sqrt n+7*n := by
  apply solve_upper (by positivity) (by positivity)
  have w : 4*(m:ℝ)^2 ≤ 3*(n:ℝ)^3+14*n*m := by exact_mod_cast h
  rw [mul_pow (Real.sqrt 3 * (n:ℝ)),mul_pow (Real.sqrt 3),Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by positivity)]
  linarith only [w]

theorem ten_upper (n : ℕ) :
    2*((minExtremalNumber n 7 10).toNat:ℝ) ≤ Real.sqrt 3*n*Real.sqrt n+7*n :=
  upper (ten_quadratic n)

lemma ternary_eval (q : ℕ) :
    Real.sqrt 3*(↑(3*q^2 : ℕ):ℝ)*Real.sqrt (3*q^2 : ℕ) = 9*(q:ℝ)^3 := by
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_sq (by positivity)]
  linear_combination 3*((q:ℝ)^3)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem erdos_766_ternary_sharp (h : 8*4096^3 ≤ 3*q^2) (power : 3^s = q) :
    9*q^3 ≤ 2*(minExtremalNumber (3*q^2) 7 10).toNat + 3*q^2 + 1 ∧
    2*(minExtremalNumber (3*q^2) 7 10).toNat ≤ 9*q^3+21*q^2 := by
  constructor
  · obtain ⟨H,_,e⟩ := minimum (3*q^2) (k := 7) (l := 10) (by decide)
    have t : mass q ≤ extremalNumber (3*q^2) H := by
      exact_mod_cast (three_lower h le_rfl power).trans e.ge
    rw [← e,ENat.toNat_natCast]
    have w : 3*q^2*(3*q-1) ≤ 2*extremalNumber (3*q^2) H+1 := by unfold mass at t; omega
    have p := Nat.mul_le_mul_left (3*q^2) (show 3*q ≤ 3*q-1+1 by omega)
    linarith only [w,p]
  have b := ten_upper (3*q^2)
  rw [ternary_eval] at b
  push_cast at b
  rw [show 7*(3*(q:ℝ)^2)=21*(q:ℝ)^2 by ring] at b
  exact_mod_cast b

#print axioms ten_upper
#print axioms erdos_766_ternary_sharp
end Bounds766.Fork
