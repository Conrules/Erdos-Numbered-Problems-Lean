import ErdosGraph3.NormPairProjectFree

/-!
# Degrees in the partially extended graph

The affine degrees rise by one in exactly the selected classes.
All added points have degree equal to the field size.
-/

noncomputable section
namespace Bounds714.Norm.Project
open Finset SimpleGraph Bounds567.Packing
open scoped Classical

variable {K I J : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {t : J ↪ I} {p q n r : ℕ}

variable [Fintype K] [Fintype I] [Fintype J]

def fibre (K : Type) [Fintype K] (i : I) : Finset (K × I) :=
  univ.filter (fun P => P.2 = i)

theorem fibre_size (K : Type) [Fintype K] (i : I) :
    #(fibre K i) = Fintype.card K := by
  have g : fibre K i = univ.image (fun x : K => (x,i)) := by
    ext ⟨x,j⟩
    simp [fibre,eq_comm]
  rw [g,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),card_univ]

lemma left_degree (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (f : Full σ a) (t : J ↪ I) (P : K × I) :
    (graph σ h t).degree (.inl P) =
      Fintype.card K - 1 + #(univ.filter (fun j => P.2 = t j)) := by
  have e : (graph σ h t).neighborFinset (.inl P) =
      (raw σ a (neg P)).disjSum (univ.filter (fun j => P.2 = t j)) := by
    ext X
    rw [mem_neighborFinset]
    cases X <;> simp [graph,Link,Rel,raw]
  rw [← card_neighborFinset_eq_degree,e,card_disjSum,raw_size h w f]

lemma right_degree (σ : K →+* K) (h : ∀ k, a k ≠ 0) (t : J ↪ I) (j : J) :
    (graph σ h t).degree (.inr j) = Fintype.card K := by
  have e : (graph σ h t).neighborFinset (.inr j) =
      (fibre K (t j)).disjSum ∅ := by
    ext X
    rw [mem_neighborFinset]
    cases X <;> simp [graph,Link,fibre]
  rw [← card_neighborFinset_eq_degree,e,card_disjSum,card_empty,add_zero,fibre_size]

#print axioms fibre_size
#print axioms left_degree
#print axioms right_degree
end Bounds714.Norm.Project
