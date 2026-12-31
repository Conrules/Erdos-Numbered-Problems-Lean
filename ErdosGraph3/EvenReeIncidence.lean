import ErdosGraph3.EvenReeInject

/-!
# Incidence from both orientations in characteristic three

Use the two direct interpolation equations for the first
two coordinates. Apply the square root of Frobenius to the
reversed equations for the remaining coordinates. The
correction in the last coordinate cancels in characteristic three.
-/

noncomputable section
namespace Bounds555.Ree
open Function Bounds572 Bounds572.Twist
open scoped Classical

variable {F : Type} [Field F] {σ : F →+* F} {x y : Point F}
  {q n k d : ℕ}

variable {c : Colour F}

lemma central [CharP F 3] (X a Y Z b c u v : F) (e : Y = b + X*a)
    (g : Z = c + X*a^2) :
    v - Y*Z + X*u - X*(-Y*a^2 + 2*Z*a - -u) = v + a^3*X^2 - b*c := by
  have t : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  rw [e,g]
  linear_combination (-X*a*(c+X*a^2))*t

theorem incident [CharP F 3] (s : ∀ t, σ (σ t) = t^3)
    (h : X x ≠ X y) (g : shade σ x y = c) :
    label (row σ c x) (col σ c y).1 = (col σ c y).2 := by
  obtain ⟨a,b⟩ := hit g
  obtain ⟨e,f⟩ := hit ((symmetric h.symm).trans g)
  have i := congrArg σ e
  have j := congrArg σ f
  simp only [map_add,map_mul,map_pow,s] at i j
  simp only [X,U,H] at a b i j
  simp only [label,row,col,Twist.slope,lo,hi,X,Y,Z,U,H,one_pow,mul_one,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination a
  · linear_combination b
  · linear_combination i
  rw [j]
  exact central _ _ _ _ _ _ _ _ a b
#print axioms central
#print axioms incident
end Bounds555.Ree
