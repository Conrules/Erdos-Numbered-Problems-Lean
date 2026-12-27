import ErdosGraph3.OctetEscape

/-!
# Two three-point parts at a nonempty cut

When the singleton count is at most the cut size, two odd
components have size at least three. With a nonempty cut both
must have size exactly three. We will choose the cheaper of the
two three-colour cuts after adding the two directions of escape.
-/

namespace Bounds811.Octet
open Finset
open scoped Classical
open SimpleGraph

variable {G : SimpleGraph I} (h : Barrier G)

theorem second_three (ho : ∀ B ∈ h.parts, Odd #B) (hq : #(isolated h) ≤ #h.cut)
    (hc : 0 < #h.cut) {B : Finset I} (hb : B ∈ h.parts) (hs : #B = 3) :
    ∃ C ∈ h.parts, C ≠ B ∧ #C = 3 := by
  by_contra! bad
  have lower (C : Finset I) (hu : C ∈ h.parts) :
      5 ≤ #(id C) + (if #C = 1 then 4 else 0) + (if C = B then 2 else 0) := by
    have := Nat.odd_iff.mp (ho C hu)
    by_cases eq : C = B
    · simp [eq,hs]
    have := bad C hu eq
    simp only [id,if_neg eq]
    split <;> omega
  have sub : h.parts.biUnion id ⊆ h.cutᶜ := by
    intro i hi
    obtain ⟨C,hC,hi⟩ := mem_biUnion.mp hi
    exact mem_compl.mpr (Finset.disjoint_left.mp (h.off C hC) hi)
  have hu := card_le_card sub
  rw [card_biUnion h.apart,card_compl,Fintype.card_fin] at hu
  have hh := card_le_univ h.cut
  rw [Fintype.card_fin] at hh
  have sum := sum_le_sum lower
  have e : (∑ C ∈ h.parts, if C = B then 2 else 0 : ℕ) = 2 := by simp [hb]
  rw [sum_const,smul_eq_mul,sum_add_distrib,e,sum_add_distrib,← sum_filter,
    sum_const,smul_eq_mul] at sum
  rw [isolated_card] at hq
  unfold singles at hq
  have := h.many
  omega

variable {V : Type*} {d m : ℕ} {a b : V → I} {U : Finset V}

theorem two_escapes (ho : ∀ B ∈ h.parts, Odd #B)
    (ha : cap a U d) (hb : cap b U d) (he : Joins G a b U)
    (hm : 8*d ≤ #U+m) {B C : Finset I} (hB : B ∈ h.parts) (h₃ : #B = 3)
    (hC : C ∈ h.parts) (h₄ : #C = 3) (hne : C ≠ B) :
    #(escape a b U B) + #(escape a b U C) ≤ #(ties a b U)+m := by
  have dis : Disjoint (escape a b U B) (escape a b U C) :=
    Finset.disjoint_left.mpr fun _ hz hy => Finset.disjoint_left.mp
      (h.apart hB hC hne.symm) (mem_filter.mp hz).2.1 (mem_filter.mp hy).2.1
  have cost := reserve h ha hb he hm
    (union_subset (into_cut h he hB) (into_cut h he hC))
    (disjoint_union_left.mpr ⟨escape_away h hB h₃,escape_away h hC h₄⟩)
  rw [card_union_of_disjoint dis] at cost
  have := Nat.mul_le_mul_right d (pay_cut h ho)
  omega

theorem earn_cut (ha : cap a U d) (hb : cap b U d) (he : Joins G a b U)
    (hm : 8*d ≤ #U+m) (ht : #(ties a b U)+m < d)
    (no : ¬ ∃ P : G.Subgraph, P.IsPerfectMatching) :
    ∃ s ∈ cuts, #(defects a b U s) ≤ 2*#(ties a b U)+m := by
  obtain ⟨h,ho⟩ := odd_barrier (show Even (Fintype.card I) by exact ⟨4,rfl⟩) no
  have cost := reserve h ha hb he hm (empty_subset _) (by simp)
  rw [card_empty,zero_add] at cost
  have hq : #(isolated h) ≤ #h.cut := by
    by_contra! large
    have hh := Nat.mul_le_mul_right d (show #h.cut+1 ≤ #(isolated h) from large)
    rw [add_mul,one_mul] at hh
    omega
  obtain ⟨B,hB,h₃⟩ := find_three h ho hq
  have hj : Joins G b a U := fun z hz ne => (he z hz ne.symm).symm
  obtain ⟨s,hs,hs'⟩ := defect_total a b U h₃
  by_cases hc : 0 < #h.cut
  · obtain ⟨C,hC,ne,h₄⟩ := second_three h ho hq hc hB h₃
    have h₁ := two_escapes h ho ha hb he hm hB h₃ hC h₄ ne
    have h₂ := two_escapes h ho hb ha hj hm hB h₃ hC h₄ ne
    rw [ties_swap a b U] at h₂
    obtain ⟨t,hu,ht'⟩ := defect_total a b U h₄
    by_cases h : #(defects a b U s) ≤ 2*#(ties a b U)+m
    · exact ⟨s,hs,h⟩
    exact ⟨t,hu,by omega⟩
  have h₁ := (card_le_card (into_cut h he hB)).trans (hb.upper _)
  have h₂ := (card_le_card (into_cut h hj hB)).trans (ha.upper _)
  rw [Nat.eq_zero_of_not_pos hc,zero_mul] at h₁ h₂
  exact ⟨s,hs,by omega⟩

#print axioms second_three
#print axioms two_escapes
#print axioms earn_cut
end Bounds811.Octet
