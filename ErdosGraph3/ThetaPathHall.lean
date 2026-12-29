import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ErdosGraph3.ThetaPathPattern

/-!
# A quantitative matching lemma via Hall's theorem

Pad the list of representatives with the same spare symbols
in every row. A perfect matching with the padding supplies a
prescribed number of distinct representatives without it.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {I J : Type*} [Fintype I] {t d : ℕ} {L : I → Finset J}

lemma pad (t : ℕ) (L : I → Finset J)
    (ht : t ≤ Fintype.card I)
    (h : ∀ S : Finset I, #S + t ≤ Fintype.card I + #(S.biUnion L)) :
    ∃ f : Fin t ↪ I, ∃ g : Fin t ↪ J, ∀ i, g i ∈ L (f i) := by
  let D := Fin (Fintype.card I - t)
  let P : Finset (J ⊕ D) := univ.image Sum.inr
  let R (i : I) : Finset (J ⊕ D) := (L i).image Sum.inl ∪ P
  have hp : #P = Fintype.card I - t := by
    unfold P
    rw [card_image_of_injective _ Sum.inr_injective,card_univ]
    exact Fintype.card_fin _
  have cond : ∀ S, #S ≤ #(S.biUnion R) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    have sub : (S.biUnion L).image Sum.inl ∪ P ⊆ S.biUnion R := by
      intro x hx
      rcases mem_union.mp hx with l|r
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp l
        obtain ⟨i,hi,u⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨i,hi,mem_union_left _ (mem_image_of_mem Sum.inl u)⟩
      exact mem_biUnion.mpr ⟨j,hj,mem_union_right _ r⟩
    have dis : Disjoint ((S.biUnion L).image Sum.inl) P := by
      rw [Finset.disjoint_left]
      intro a u v
      obtain ⟨b,_,rfl⟩ := mem_image.mp u
      obtain ⟨_,_,e⟩ := mem_image.mp v
      cases e
    have s := card_le_card sub
    rw [card_union_of_disjoint dis,card_image_of_injective _ Sum.inl_injective,hp] at s
    specialize h S
    omega
  obtain ⟨F,inj,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp cond
  let A := univ.filter fun i => F i ∈ (L i).image (Sum.inl (β := D))
  have u : (univ \ A).image F ⊆ P := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_union.mp (m i)).resolve_left fun e =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have s := card_le_card u
  rw [card_image_of_injective _ inj,card_sdiff_of_subset (subset_univ _),card_univ,hp] at s
  have c : t ≤ #A := by omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card A by rw [Fintype.card_fin,Fintype.card_coe]; exact c)
  let a : Fin t ↪ I := f.trans (Function.Embedding.subtype _)
  have v (i : Fin t) : ∃ y ∈ L (a i), Sum.inl y = F (a i) :=
    mem_image.mp (mem_filter.mp (f i).property).2
  choose g mg eg using v
  have ig : Function.Injective g := by
    intro i j eq
    apply a.injective
    apply inj
    rw [← eg,← eg,eq]
  exact ⟨a,⟨g,ig⟩,mg⟩

omit [Fintype I] in
lemma incidence (L : I → Finset J) (S : Finset I) (U : Finset J)
    (sub : ∀ i ∈ S, L i ⊆ U) :
    (∑ i ∈ S, #(L i)) = ∑ j ∈ U, #(S.filter fun i => j ∈ L i) := by
  have f (j : J) : #(S.filter fun i => j ∈ L i) =
      ∑ i ∈ S, if j ∈ L i then (1 : ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp_rw [f]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have e : U.filter (· ∈ L i) = L i := by
    ext j
    exact ⟨fun m => (mem_filter.mp m).2,fun m => mem_filter.mpr ⟨sub i hi m,m⟩⟩
  rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]

theorem many_entries (row : ∀ i, #(L i) ≤ d)
    (col : ∀ j, #(univ.filter fun i => j ∈ L i) ≤ d)
    (e : (t-1)*d < ∑ i, #(L i)) :
    ∃ f : Fin t ↪ I, ∃ g : Fin t ↪ J, ∀ i, g i ∈ L (f i) := by
  have bound (A : Finset I) : (∑ i ∈ A, #(L i)) ≤ #A*d := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := A) (fun i _ => row i)
  have dim : t ≤ Fintype.card I := by
    have a := lt_of_mul_lt_mul_right (e.trans_le (bound univ)) (Nat.zero_le d)
    rw [card_univ] at a
    omega
  apply pad t L dim
  intro S
  have w : (∑ i ∈ S, #(L i)) ≤ #(S.biUnion L)*d := by
    rw [incidence L S (S.biUnion L)
      (fun i hi _ m => mem_biUnion.mpr ⟨i,hi,m⟩)]
    have a (j : J) : #(S.filter fun i => j ∈ L i) ≤ d :=
      (card_le_card (filter_subset_filter _ (subset_univ S))).trans (col j)
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s := S.biUnion L) (fun j _ => a j)
  have r := Nat.add_le_add w (bound (univ \ S))
  rw [add_comm (∑ i ∈ S, #(L i)),sum_sdiff (subset_univ S)] at r
  rw [← add_mul,card_sdiff_of_subset (subset_univ S),card_univ] at r
  have v := lt_of_mul_lt_mul_right (e.trans_le r) (Nat.zero_le d)
  have c := card_le_univ S
  omega

#print axioms incidence
#print axioms many_entries
#print axioms pad
end Bounds766.Theta
