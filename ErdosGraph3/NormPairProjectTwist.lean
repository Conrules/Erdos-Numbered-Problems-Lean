import ErdosGraph3.NormPairRows

/-!
# Using a difference instead of a sum

Negate the first coordinate on one side of the incidence matrix.
The norm is even, so the matrix stays symmetric. The diagonal
now vanishes, eliminating the degree loss from absolute points.
-/

noncomputable section
namespace Bounds714.Norm.Project
open Finset SimpleGraph Bounds567.Packing
open scoped Classical

variable {K I J : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {t : J ↪ I} {p q n r : ℕ}

def neg (P : K × I) : K × I := (-P.1, P.2)

lemma neg_inj : Function.Injective (neg (K := K) (I := I)) :=
  fun _ _ e => by
    have m := congrArg Prod.snd e
    exact Prod.ext (neg_injective (congrArg Prod.fst e)) m

def Rel (σ : K →+* K) (a : I → K) (P X : K × I) := Joined σ a (neg P) X

lemma Rel.swap (u : Rel σ a P X) : Rel σ a X P := by
  have f (x : K) : N σ (-x) = N σ x := by rw [N,N,map_neg,neg_mul_neg]
  change N σ (-P.1+X.1) = a P.2*a X.2 at u
  change N σ (-X.1+P.1) = a X.2*a P.2
  rw [show -X.1+P.1 = -(-P.1+X.1) by ring,f,u,mul_comm]

lemma Rel.distinct (u : Rel σ a P X) (h : ∀ k, a k ≠ 0) : P ≠ X := by
  rintro rfl
  exact Joined.nonzero u h (neg_add_cancel _)

theorem finite_case (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (l : P ≠ Q) (m : P ≠ R) (b : Q ≠ R)
    (u : Rel σ a P X) (v : Rel σ a P Y) (s : Rel σ a P Z)
    (i : Rel σ a Q X) (j : Rel σ a Q Y) (k : Rel σ a Q Z)
    (e : Rel σ a R X) (f : Rel σ a R Y) (g : Rel σ a R Z) :
    X = Y ∨ X = Z ∨ Y = Z :=
  at_most_two h w (neg_inj.ne l) (neg_inj.ne m) (neg_inj.ne b) u v s i j k e f g

#print axioms neg_inj
#print axioms Rel.swap
#print axioms Rel.distinct
#print axioms finite_case
end Bounds714.Norm.Project
