import ErdosGraph3.RamseySquareRepresent

/-!
# Controlling one part of a mixed edge

One large part and a few outside points bound both the total
number of represented parts and every other part size. In the
opposite direction, many distinct labels leave little room for
a single part.
-/

noncomputable section
namespace Bounds562.Step.Square
open Finset Bounds86
open scoped Classical

variable {V I : Type} {f : V → I} {S T U : Finset V} {D : Finset I}
  {k m n r d e l s : ℕ} {i j : I}

def fiber (f : V → I) (S : Finset V) (i : I) :=
  S.filter fun x => f x = i

lemma sub (f : V → I) (S : Finset V) (i : I) : fiber f S i ⊆ S :=
  filter_subset _ _

lemma fiber_mono (a : T ⊆ S) : fiber f T i ⊆ fiber f S i :=
  filter_subset_filter _ a

lemma load_labels (f : V → I) (S : Finset V) (i : I) :
    #(fiber f S i) + #(S.image f) ≤ #S+1 := by
  let R := S \ fiber f S i
  have v : S.image f ⊆ insert i (R.image f) := by
    intro a x
    obtain ⟨w,b,rfl⟩ := mem_image.mp x
    by_cases e : f w = i
    · exact mem_insert.mpr (.inl e)
    have w' : w ∈ R := mem_sdiff.mpr ⟨b,fun t => e (mem_filter.mp t).2⟩
    exact mem_insert_of_mem (mem_image_of_mem f w')
  have := (card_le_card v).trans (card_insert_le _ _)
  have t : #(R.image f) ≤ #R := card_image_le
  have y : #R = #S - #(fiber f S i) := card_sdiff_of_subset (sub f S i)
  have := card_le_card (sub f S i)
  omega

lemma load_two (f : V → I) (S : Finset V) (a : i ≠ j) :
    #(fiber f S i) + #(fiber f S j) ≤ #S := by
  have w : Disjoint (fiber f S i) (fiber f S j) :=
    disjoint_left.mpr fun _ x y =>
      a ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
  rw [←card_union_of_disjoint w]
  exact card_le_card (union_subset (sub _ _ _) (sub _ _ _))

lemma one_label (p : 0 < #S) (v : #(S.image f) ≤ 1) :
    ∃ i, fiber f S i = S := by
  obtain ⟨x,h⟩ := card_pos.mp p
  refine ⟨f x,Subset.antisymm (sub _ _ _) ?_⟩
  intro y e
  exact mem_filter.mpr ⟨e,card_le_one.mp v _ (mem_image_of_mem _ e) _ (mem_image_of_mem _ h)⟩

lemma rectangle (a : #(S.image f) ≤ d) (b : ∀ i, #(fiber f S i) ≤ e) :
    #S ≤ d*e := by
  calc
    #S = ∑ i ∈ S.image f, #(fiber f S i) := card_eq_sum_card_image f S
    _ ≤ ∑ _i ∈ S.image f, e := sum_le_sum fun i _ => b i
    _ ≤ d * e := by simpa using Nat.mul_le_mul_right e a

theorem select_fiber (a : d ≤ #(fiber f S i)) (b : #(fiber f S i)+e ≤ #S) :
    ∃ E ⊆ S, #E = d+e ∧ #(fiber f E i) = d := by
  obtain ⟨A,l,g⟩ := exists_subset_card_eq a
  obtain ⟨B,u,h⟩ := exists_subset_card_eq
    (show e ≤ #(S \ fiber f S i) by rw [card_sdiff_of_subset (sub _ _ _)]; omega)
  have v : Disjoint A B := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (u y)).2 (l x)
  have f' : fiber f (A ∪ B) i = A := by
    apply Subset.antisymm
    · intro x y
      obtain ⟨w,e⟩ := mem_filter.mp y
      exact (mem_union.mp w).resolve_right fun j =>
        (mem_sdiff.mp (u j)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (u j)).1,e⟩)
    exact fun _ y => mem_filter.mpr ⟨mem_union_left _ y,(mem_filter.mp (l y)).2⟩
  exact ⟨A ∪ B,union_subset (l.trans (sub _ _ _)) (u.trans sdiff_subset),
    by rw [card_union_of_disjoint v,g,h],by rw [f',g]⟩

#print axioms load_labels
#print axioms rectangle
#print axioms select_fiber
end Bounds562.Step.Square
