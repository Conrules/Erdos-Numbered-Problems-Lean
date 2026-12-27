import ErdosGraph3.TwelveCross

/-!
# A uniform core by deletion

Remove the vertices with many wrong edges to other groups.
A remaining vertex has few errors to its own group as well,
since almost all d edges of colour 11 go to that group.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d C r s t : ℕ}


variable {τ : V → I}

theorem local_errors (hc : Balanced c d) (x : V) (j : I)
    (hu : U j ⊆ group τ j) (hg : #(group τ j) ≤ d+C) :
    #(U j) ≤ profile c U x j (L (τ x) j) + (C + #(faults c τ x)) := by
  by_cases h : τ x = j
  · have sub : ({y | edge c 11 x y} : Finset V) ⊆
        pool c U x j (L (τ x) j) ∪ faults c τ x ∪ (group τ j \ U j) := by
      intro y hy
      obtain ⟨_,hne,he⟩ := mem_filter.mp hy
      by_cases hy' : y ∈ U j
      · apply mem_union_left
        apply mem_union_left
        exact mem_filter.mpr ⟨hy',hne,by rw [h,diag]; exact he⟩
      by_cases hy'' : y ∈ group τ j
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy'',hy'⟩)
      have hn : τ x ≠ τ y := fun e => hy'' (in_group_iff.mpr (e.symm.trans h))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,hn,fun eq => hn ((diag_iff _ _).mp (eq.symm.trans he))⟩))
    have hs := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [edge_card hc] at hs
    have ht := card_sdiff_add_card_eq_card hu
    unfold profile
    omega
  have sub : U j ⊆ pool c U x j (L (τ x) j) ∪ faults c τ x := by
    intro y hy
    have he := in_group_iff.mp (hu hy)
    have hn : τ x ≠ τ y := fun e => h (e.trans he)
    by_cases ha : c x y = L (τ x) (τ y)
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,fun e => hn (congrArg τ e),he ▸ ha⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn,ha⟩)
  have hs := (card_le_card sub).trans (card_union_le _ _)
  unfold profile
  omega

theorem prune [Nonempty V] (hc : Balanced c d) (hd : 0 < d)
    (hg : ∀ i, #(group τ i) ≤ 11*d) (he : #(errors c τ) ≤ C*d)
    (hr : C*d ≤ t*(r+1)) (hs : s + 11*C + t ≤ d+1) :
    ∃ U, Core c U s (C+r) ∧ Correct U τ := by
  have hu := fun i => group_upper hc hd he i (hg i)
  have hm : #(overloaded c τ r) ≤ t := Nat.le_of_mul_le_mul_right
    ((over_cost _ _ _).trans (he.trans hr)) (by omega)
  have each (i : I) : ∃ A ⊆ group τ i \ overloaded c τ r, #A = s := by
    apply exists_subset_card_eq
    have hn := card_le_card_sdiff_add_card (s := group τ i) (t := overloaded c τ r)
    have := group_lower hc hu i
    omega
  choose U hsub hsize using each
  have inc (i) : U i ⊆ group τ i := (hsub i).trans sdiff_subset
  have ht : Correct U τ := fun i _ hx => in_group_iff.mp (inc i hx)
  refine ⟨U,⟨hsize,?_,?_⟩,ht⟩
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj => ne ((ht i _ hi).symm.trans (ht j _ hj))
  intro i x hx j
  have hx' : #(faults c τ x) ≤ r := by
    by_contra! bad
    exact (mem_sdiff.mp (hsub i hx)).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)
  have hh := local_errors hc x j (inc j) (hu j)
  rw [hsize,ht i _ hx] at hh
  omega

#print axioms local_errors
#print axioms prune
end Bounds811.Twelve
