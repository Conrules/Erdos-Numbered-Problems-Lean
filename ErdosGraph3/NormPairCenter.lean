import ErdosGraph3.NormPairQuadratic

/-!
# Putting a shared neighbour in norm coordinates

For P and Q with a shared neighbour X, translate the inverse
of the first coordinate sum by the inverse of Q₁−P₁. Its
norm depends only on P and Q, and its value recovers X.
-/

noncomputable section
namespace Bounds714.Norm
open Finset SimpleGraph
open scoped Classical

variable {K I : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {p q n r : ℕ}

def Joined (σ : K →+* K) (a : I → K) (P X : K × I) : Prop :=
  N σ (P.1 + X.1) = a P.2 * a X.2

def position (P Q X : K × I) := (P.1 + X.1)⁻¹ + (Q.1-P.1)⁻¹

def radius (σ : K →+* K) (a : I → K) (P Q : K × I) :=
  a Q.2 / (N σ (Q.1-P.1) * a P.2)

lemma Joined.swap (i : Joined σ a P X) : Joined σ a X P := by
  rw [Joined,add_comm,mul_comm]
  exact i

lemma Joined.nonzero (i : Joined σ a P X) (h : ∀ k, a k ≠ 0) : P.1 + X.1 ≠ 0 := by
  intro m
  have b := mul_ne_zero (h P.2) (h X.2)
  rw [Joined,m,N,zero_mul] at i
  exact b i.symm

lemma Joined.equal (i : Joined σ a P X) (j : Joined σ a Q X)
    (h : ∀ k, a k ≠ 0) (w : Function.Injective a) (l : P.1 = Q.1) : P = Q := by
  unfold Joined at i j
  rw [l] at i
  exact Prod.ext l (w (mul_right_cancel₀ (h X.2) (i.symm.trans j)))

lemma position_eq (i : Joined σ a P X) (j : Joined σ a P Y)
    (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (e : position P Q X = position P Q Y) : X = Y := by
  rw [position,position] at e
  exact i.swap.equal j.swap h w (add_left_cancel (inv_injective (add_right_cancel e)))

lemma fraction (i : x+y ≠ 0) (j : z-x ≠ 0) :
    (z-x)*(x+y)*((x+y)⁻¹+(z-x)⁻¹) = z+y := by
  field_simp
  ring

lemma equation (i : Joined σ a P X) (j : Joined σ a Q X)
    (h : ∀ k, a k ≠ 0) (w : Function.Injective a) (d : P ≠ Q) :
    N σ (position P Q X) = radius σ a P Q := by
  have g : Q.1-P.1 ≠ 0 := sub_ne_zero.mpr (fun e => d (i.equal j h w e.symm))
  have t := congrArg (N σ) (fraction (i.nonzero h) g)
  unfold Joined at i j
  rw [mul,mul,i,j] at t
  rw [position,radius,eq_div_iff (mul_ne_zero (ne g) (h _))]
  apply mul_right_cancel₀ (h X.2)
  rw [← t]
  ring

#print axioms Joined.equal
#print axioms position_eq
#print axioms equation
end Bounds714.Norm
