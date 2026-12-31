import ErdosGraph3.NormPairProjectAffine

/-!
# Adjoining an arbitrary set of points at infinity

A point at infinity with label i joins the entire affine class
of label i. Points at infinity are independent. A triple from
one class has at most one common neighbour of either kind.
-/

noncomputable section
namespace Bounds714.Norm.Project
open Finset SimpleGraph Bounds567.Packing
open scoped Classical

variable {K I J : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {t : J ↪ I} {p q n r : ℕ}

abbrev V (K I J : Type) := (K × I) ⊕ J

def Link (σ : K →+* K) (a : I → K) (t : J ↪ I) : V K I J → V K I J → Prop
  | .inl P, .inl X => Rel σ a P X
  | .inl P, .inr j => P.2 = t j
  | .inr j, .inl P => P.2 = t j
  | .inr _, .inr _ => False

lemma Link.swap {A B : V K I J} (e : Link σ a t A B) : Link σ a t B A := by
  cases A <;> cases B
  · exact Rel.swap e
  all_goals exact e

def graph (σ : K →+* K) (h : ∀ k, a k ≠ 0) (t : J ↪ I) : SimpleGraph (V K I J) where
  Adj := Link σ a t
  symm := ⟨fun _ _ e => e.swap⟩
  loopless := ⟨by
    rintro (P|i) e
    · exact Rel.distinct e h rfl
    · exact e⟩

def Common (σ : K →+* K) (a : I → K) (t : J ↪ I)
    (P Q R : K × I) (A : V K I J) :=
  Link σ a t (.inl P) A ∧ Link σ a t (.inl Q) A ∧ Link σ a t (.inl R) A

lemma side_inj (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (l : P ≠ Q) (m : P ≠ R) (b : Q ≠ R)
    (d : Q.2 = P.2) (e : R.2 = P.2) {A B : V K I J}
    (u : Common σ a t P Q R A) (v : Common σ a t P Q R B)
    (c : A.isLeft = B.isLeft) : A = B := by
  cases A with
  | inl X =>
    cases B with
    | inr _ => contradiction
    | inl Y =>
      exact congrArg Sum.inl (one_affine h w l m b d e
        u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2)
  | inr i =>
    cases B with
    | inl _ => contradiction
    | inr j =>
      have f : P.2 = t i := u.1
      have g : P.2 = t j := v.1
      exact congrArg Sum.inr (t.injective (f.symm.trans g))

#print axioms Link.swap
#print axioms side_inj
end Bounds714.Norm.Project
