import ErdosGraph3.NormPairProjectDegree

/-!
# The number of edges throughout the interpolation

Each new point gives a full fibre of new neighbours, with no
overlap in the added edges. At the upper endpoint the resulting
graph is regular.
-/

noncomputable section
namespace Bounds714.Norm.Project
open Finset SimpleGraph Bounds567.Packing
open scoped Classical

variable {K I J : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {t : J ↪ I} {p q n r : ℕ}

variable [Fintype K] [Fintype I] [Fintype J]

theorem cross (K : Type) [Fintype K] (t : J ↪ I) :
    ∑ P : K × I, #(univ.filter (fun j => P.2 = t j)) = Fintype.card J * Fintype.card K := by
  calc
    _ = ∑ j : J, #(fibre K (t j)) :=
      by simp only [fibre,card_filter]; rw [sum_comm]
    _ = _ := by simp [fibre_size]

theorem count (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (f : Full σ a) (t : J ↪ I) :
    2 * #(graph σ h t).edgeFinset = Fintype.card K * Fintype.card I * (Fintype.card K-1) +
      2 * Fintype.card J * Fintype.card K := by
  rw [← sum_degrees_eq_twice_card_edges,Fintype.sum_sum_type]
  simp only [left_degree h w f,right_degree,sum_add_distrib,cross,sum_const,
    card_univ,smul_eq_mul,Fintype.card_prod]
  ring

theorem regular (h : ∀ k, a k ≠ 0) (w : Function.Injective a) (f : Full σ a) :
    (graph σ h (Function.Embedding.refl I)).IsRegularOfDegree (Fintype.card K) := by
  rintro (P|j)
  · rw [left_degree h w f]
    have e : univ.filter (fun j => P.2 = (Function.Embedding.refl I) j) = {P.2} := by
      ext i; simp [eq_comm]
    rw [e,card_singleton,Nat.sub_add_cancel (Fintype.card_pos_iff.mpr inferInstance)]
  · exact right_degree ..

#print axioms cross
#print axioms count
#print axioms regular
end Bounds714.Norm.Project
