import ErdosGraph3.TwelveWeight

/-!
# Why a large type forces extra incorrect edges

At least one class has more than d vertices. Every outside vertex
must have an incorrect edge to it. Each class of size at most d
also forces a diagonal-colour edge to another class at every
one of its vertices.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d s e : ℕ}

variable {τ : V → I} {x : V} {i : I}

def group (τ : V → I) (i : I) : Finset V := {x | τ x = i}

@[simp] theorem in_group_iff : x ∈ group τ i ↔ τ x = i := by simp [group]

theorem big_type [Nonempty V] (hc : Balanced c d) (τ : V → I) :
    ∃ i, d < #(group τ i) := by
  by_contra! bad
  have h := sum_le_sum (s := univ) (fun i _ => bad i)
  unfold group at h
  rw [sum_card_fiberwise_eq_card_filter univ univ τ] at h
  obtain ⟨x⟩ := ‹Nonempty V›
  have hV := hc.order x
  simp only [Fintype.card_fin] at hV
  simp [hV] at h

theorem core_outside (h : Core c U s e) (ht : Correct U τ)
    (T : Finset I) (Y : Finset V) (hy : ∀ x, x ∈ Y → τ x ∈ T) :
    (12-#T)*s ≤ #Yᶜ := by
  have sub : Tᶜ.biUnion U ⊆ Yᶜ := by
    intro x hx
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hx
    apply mem_compl.mpr
    intro hY
    have := hy x hY
    rw [ht _ _ hi'] at this
    exact (mem_compl.mp hi) this
  have hs : ((Tᶜ : Finset I) : Set I).PairwiseDisjoint U := by
    intro i _ j _ ij
    exact h.disj (mem_univ i) (mem_univ j) ij
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion hs]
  simp [h.size,card_compl]

theorem large_error (hc : Balanced c d) (hi : d < #(group τ i)) (hx : τ x ≠ i) :
    ∃ y ∈ group τ i, 4 ≤ weight c τ x y := by
  by_contra! bad
  have h : group τ i ⊆ ({y | edge c (L (τ x) i) x y} : Finset V) := by
    intro y hy
    have he := in_group_iff.mp hy
    have hn : τ x ≠ τ y := he.symm ▸ hx
    have ha : c x y = L (τ x) (τ y) := by
      by_contra hn'
      exact (bad y hy).not_ge (wrong_weight hn hn')
    refine mem_filter.mpr ⟨mem_univ _,fun eq => hn (congrArg τ eq),?_⟩
    exact ha.trans (congrArg _ he)
  exact hi.not_ge ((card_le_card h).trans (edge_card hc _ _).le)

theorem small_error (hc : Balanced c d) (hx : #(group τ (τ x)) ≤ d) :
    ∃ y, weight c τ x y = 5 := by
  by_contra! bad
  have h : ({y | edge c 11 x y} : Finset V) ⊆ (group τ (τ x)).erase x := by
    intro y hy
    obtain ⟨_,ne,he⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨ne.symm,in_group_iff.mpr ?_⟩
    by_contra ne'
    exact bad y (five (Ne.symm ne') he)
  have hr := card_le_card h
  have hu : x ∈ group τ (τ x) := in_group_iff.mpr rfl
  have := card_pos.mpr ⟨x,hu⟩
  rw [edge_card hc,card_erase_of_mem hu] at hr
  omega

#print axioms large_error
#print axioms small_error
end Bounds811.Twelve
