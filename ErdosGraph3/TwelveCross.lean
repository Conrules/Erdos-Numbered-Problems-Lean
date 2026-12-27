import ErdosGraph3.TwelveClasses

/-!
# Size control from errors between distinct groups

No restrictions are imposed on the colours inside a group. We count
both orientations of a wrong edge between groups. If the groups
are not too large, O(d) such errors force all twelve sizes to
lie within O(1) of d.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d C r : ℕ}


variable {τ : V → I}

def crossWrong (c : V → V → I) (τ : V → I) (x y : V) : Prop :=
  τ x ≠ τ y ∧ c x y ≠ L (τ x) (τ y)

def errors (c : V → V → I) (τ : V → I) := arcs univ univ (crossWrong c τ)

def faults (c : V → V → I) (τ : V → I) (x : V) : Finset V := {y | crossWrong c τ x y}

def overloaded (c : V → V → I) (τ : V → I) (r : ℕ) : Finset V := {x | r < #(faults c τ x)}

theorem cost (A : Finset V) (h : ∀ x ∈ A, r ≤ #(faults c τ x)) :
    #A*r ≤ #(errors c τ) := by
  have hs := sum_le_sum h
  rw [sum_const,smul_eq_mul] at hs
  rw [errors,count_arcs]
  exact hs.trans (sum_le_sum_of_subset (subset_univ _))

theorem over_cost (c : V → V → I) (τ : V → I) (r : ℕ) :
    #(overloaded c τ r)*(r+1) ≤ #(errors c τ) :=
  cost _ (fun _ hx => (mem_filter.mp hx).2)

theorem size_from_outside (hc : Balanced c d) (i : I) (x : V) (hx : τ x ≠ i) :
    #(group τ i) ≤ d + #(faults c τ x) := by
  have sub : group τ i ⊆ ({y | edge c (L (τ x) i) x y} : Finset V) ∪ faults c τ x := by
    intro y hy
    have he := in_group_iff.mp hy
    have hn : τ x ≠ τ y := fun e => hx (e.trans he)
    by_cases eq : c x y = L (τ x) (τ y)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        fun h => hn (congrArg τ h),he ▸ eq⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn,eq⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  rwa [edge_card hc] at this

theorem group_upper [Nonempty V] (hc : Balanced c d) (hd : 0 < d)
    (he : #(errors c τ) ≤ C*d) (i : I) (hi : #(group τ i) ≤ 11*d) :
    #(group τ i) ≤ d+C := by
  by_contra! bad
  have hh : #(group τ i)ᶜ*(C+1) ≤ C*d := by
    refine le_trans (cost _ ?_) he
    intro x hx
    have hn : τ x ≠ i := fun h => mem_compl.mp hx (in_group_iff.mpr h)
    have := size_from_outside hc i x hn
    omega
  have hu : d ≤ #(group τ i)ᶜ := by
    obtain ⟨x⟩ := ‹Nonempty V›
    rw [card_compl,hc.order x,Fintype.card_fin]
    omega
  linarith only [hh,Nat.mul_le_mul_right (C+1) hu,hd]

theorem group_lower [Nonempty V] (hc : Balanced c d)
    (h : ∀ i, #(group τ i) ≤ d+C) (i : I) :
    d+1 ≤ #(group τ i) + 11*C := by
  have hs : (∑ j, #(group τ j)) = 12*d+1 := by
    obtain ⟨x⟩ := ‹Nonempty V›
    unfold group
    rw [sum_card_fiberwise_eq_card_filter univ univ τ]
    simp [hc.order x]
  have hu := sum_le_sum (s := univ.erase i) (fun j _ => h j)
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin] at hu
  rw [← add_sum_erase _ _ (mem_univ i)] at hs
  omega

#print axioms over_cost
#print axioms group_upper
#print axioms group_lower
end Bounds811.Twelve
