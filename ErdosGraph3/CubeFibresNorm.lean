import ErdosGraph3.CubeFibresCount
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.FieldTheory.Finite.Basic

/-!
# Two quadratic forms over primes congruent to three modulo eight

The form a²+b² vanishes only at the origin. The form
(a+b)²−2a² will control the common-neighbour equations.
Every nonzero value of the first form has the same
number of representations, by multiplication of norms.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {F : Type*} [Field F] {x y u v a b c d z : F}

lemma nonsq (h : ¬ IsSquare d) (e : x^2 = d*y^2) : y = 0 := by
  by_contra t
  apply h
  refine ⟨x/y,?_⟩
  rw [← sq,div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 2 t)]

lemma norm_zero (h : ¬ IsSquare (-1:F)) (e : x^2+y^2 = 0) : x = 0 ∧ y = 0 := by
  have t := nonsq h (show x^2 = -1*y^2 by linear_combination e)
  rw [t,zero_pow (by decide),add_zero,sq_eq_zero_iff] at e
  exact ⟨e,t⟩

def norm (x : F × F) := x.1^2+x.2^2

def turn (a b : F) (x : F × F) := (a*x.1-b*x.2,b*x.1+a*x.2)

lemma turn_norm (a b : F) (x : F × F) :
    norm (turn a b x) = (a^2+b^2)*norm x := by
  simp only [turn,norm]
  ring

lemma turn_inj (h : a^2+b^2 ≠ 0) : Function.Injective (turn a b) := by
  intro x y e
  have u := congrArg Prod.fst e
  have v := congrArg Prod.snd e
  simp only [turn] at u v
  apply Prod.ext
  · apply mul_left_cancel₀ h
    linear_combination a*u + b*v
  apply mul_left_cancel₀ h
  linear_combination -b*u + a*v

variable [Fintype F]

def circle (c : F) := univ.filter fun x : F × F => norm x = c

lemma on_circle {p : F × F} : p ∈ circle c ↔ norm p = c := by simp [circle]

lemma compare_circle (rep : ∀ t : F, ∃ a b, a^2+b^2 = t) (h : c ≠ 0) (g : d ≠ 0) :
    #(circle c) ≤ #(circle d) := by
  obtain ⟨a,b,e⟩ := rep (d/c)
  apply card_le_card_of_injOn (turn a b)
  · intro x hx
    rw [mem_coe,on_circle,turn_norm,e,on_circle.mp hx,div_mul_cancel₀ _ h]
  exact (turn_inj (by rw [e]; exact div_ne_zero g h)).injOn

#print axioms norm_zero
#print axioms turn_inj
#print axioms compare_circle
end Bounds576
