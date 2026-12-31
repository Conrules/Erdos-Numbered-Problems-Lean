import ErdosGraph3.PackCommon
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Erdős 714: a two-solution lemma for the norm graph

For N(x) = x σ(x), the equations N(z)=b and N(z+d)=c
have at most two common solutions when d is nonzero.
A subtraction after multiplying by z suffices. The
endomorphism need not yet be the finite-field Frobenius.
-/

noncomputable section
namespace Bounds714.Norm
open Finset SimpleGraph
open scoped Classical

variable {K I : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {p q n r : ℕ}

def N (σ : K →+* K) (x : K) := x * σ x

lemma mul (σ : K →+* K) (x y : K) : N σ (x*y) = N σ x * N σ y := by
  rw [N,N,N,map_mul]
  ring

lemma ne (h : x ≠ 0) : N σ x ≠ 0 :=
  mul_ne_zero h ((map_ne_zero_iff σ σ.injective).mpr h)

lemma shift (z d : K) (σ : K →+* K) :
    σ d * z^2 + d * N σ z = (N σ (z+d) - N σ z - N σ d) * z := by
  simp only [N,map_add]
  ring

lemma secant (h : x ≠ y) (l : N σ x = b) (m : N σ y = b)
    (i : N σ (x+d) = c) (j : N σ (y+d) = c) :
    σ d * (x+y) = c-b-N σ d := by
  have a := shift x d σ
  have f := shift y d σ
  rw [i,l] at a
  rw [j,m] at f
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  linear_combination a - f

theorem two_solutions (h : d ≠ 0)
    (l : N σ x = b) (m : N σ y = b) (n : N σ z = b)
    (i : N σ (x+d) = c) (j : N σ (y+d) = c) (k : N σ (z+d) = c) :
    x = y ∨ x = z ∨ y = z := by
  by_cases w : x = y
  · exact Or.inl w
  by_cases t : x = z
  · exact Or.inr (Or.inl t)
  have q := (secant w l m i j).trans (secant t l n i k).symm
  exact Or.inr (Or.inr (add_left_cancel (mul_left_cancel₀
    ((map_ne_zero_iff σ σ.injective).mpr h) q)))

#print axioms mul
#print axioms ne
#print axioms secant
#print axioms two_solutions
end Bounds714.Norm
