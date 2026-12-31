import ErdosGraph3.NormPairProjectTwist

/-!
# Three points with equal labels

Two distinct common neighbours would give three solutions
of the same two norm equations. This leaves room for one
additional common neighbour at infinity.
-/

noncomputable section
namespace Bounds714.Norm.Project
open Finset SimpleGraph Bounds567.Packing
open scoped Classical

variable {K I J : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {t : J ↪ I} {p q n r : ℕ}

theorem one_affine (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (l : P ≠ Q) (m : P ≠ R) (b : Q ≠ R)
    (d : Q.2 = P.2) (e : R.2 = P.2)
    (u : Rel σ a P X) (v : Rel σ a Q X) (s : Rel σ a R X)
    (i : Rel σ a P Y) (j : Rel σ a Q Y) (k : Rel σ a R Y) : X = Y := by
  by_contra z
  have t : -Y.1+X.1 ≠ 0 := by
    intro p
    have r : X.1 = Y.1 := by linear_combination p
    exact z (Joined.equal (Joined.swap u) (Joined.swap i) h w r)
  have c (A B : K × I) (f : Rel σ a A B) (g : A.2 = P.2) :
      N σ (-B.1 + A.1) = a B.2 * a P.2 := by rw [← g]; exact f.swap
  have o (x : K) : -X.1+x+(-Y.1+X.1) = -Y.1+x := by ring
  rcases two_solutions t (c P X u rfl) (c Q X v d) (c R X s e)
    (c := a Y.2*a P.2) (by rw [o]; exact c P Y i rfl)
    (by rw [o]; exact c Q Y j d) (by rw [o]; exact c R Y k e) with p|p|p
  · exact l (Prod.ext (add_left_cancel p) d.symm)
  · exact m (Prod.ext (add_left_cancel p) e.symm)
  · exact b (Prod.ext (add_left_cancel p) (d.trans e.symm))

#print axioms one_affine
end Bounds714.Norm.Project
