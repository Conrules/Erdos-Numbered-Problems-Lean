import ErdosGraph3.ConfigFlex

/-!
# A largest family separates the ground sets

No remaining edge touches a largest flexible family.
If there is a remaining edge then the largest family
uses the full vertex allowance.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

lemma Flex.join (u : Flex h E) (v : Flex h S) (i : Disjoint E S)
    (t : #(ground E) ≤ h * #E) : Flex h (E ∪ S) := by
  intro j p
  rw [card_union_of_disjoint i] at p
  by_cases q : j ≤ #E
  · obtain ⟨F,b,w,y⟩ := u j q
    exact ⟨F,b.trans subset_union_left,w,y⟩
  obtain ⟨F,b,w,y⟩ := v (j-#E) (by omega)
  have r : #E + #F = j := by omega
  refine ⟨E ∪ F,union_subset_union (Subset.refl E) b,
    (card_union_of_disjoint (disjoint_of_subset_right b i)).trans r,?_⟩
  rw [ground_union,← r,Nat.mul_add]
  rw [← w] at y
  exact (card_union_le _ _).trans (by omega)

structure Largest (H S : Finset (Finset V)) (h : ℕ) : Prop where
  sub : S ⊆ H
  nonempty : S.Nonempty
  flex : Flex h S
  max : ∀ ⦃F⦄, F ⊆ H → Flex h F → #F ≤ #S

lemma largest (a : Uniform H (h+1)) (n : H.Nonempty) : ∃ S, Largest H S h := by
  let P := H.powerset.filter (Flex h)
  obtain ⟨e,m⟩ := n
  have w : ({e} : Finset (Finset V)) ∈ P :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),Flex.single (a m)⟩
  obtain ⟨S,b,t⟩ := exists_max_image P card ⟨_,w⟩
  obtain ⟨u,j⟩ := mem_filter.mp b
  exact ⟨S,mem_powerset.mp u,card_pos.mp (lt_of_lt_of_le (by simp) (t _ w)),
    j,fun F s v => t F (mem_filter.mpr ⟨mem_powerset.mpr s,v⟩)⟩

lemma Largest.boundary (w : Largest H S h) (a : Uniform H (h+1)) (p : e ∈ H \ S) :
    Disjoint (ground S) e ∧ #(ground S) = h * #S+1 := by
  obtain ⟨m,n⟩ := mem_sdiff.mp p
  have y : ¬ Flex h (insert e S) := by
    intro b
    have i := w.max (insert_subset m w.sub) b
    rw [card_insert_of_notMem n] at i
    omega
  have z : ¬ ((ground S ∩ e).Nonempty ∨ #(ground S) ≤ h * #S) :=
    fun t => y (w.flex.attach n (a m) t)
  have b := w.flex.full
  rw [not_or] at z
  exact ⟨disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp z.1),by omega⟩

#print axioms Flex.join
#print axioms largest
#print axioms Largest.boundary
end Bounds1157
