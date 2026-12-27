import ErdosGraph3.TwelveCore

/-!
# Hall's condition with a single deficit budget

Rows of the profile need not have a common lower bound. Instead,
the shortages of all twelve groups share one budget. Only the
loss for the possible loop is paid separately in each group.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d b q : ℕ}


def shortage (U : I → Finset V) (d : ℕ) := ∑ i, (d-#(U i))

omit [Fintype V] in
theorem profile_lower (c : V → V → I) (U : I → Finset V) (d : ℕ) (x : V)
    (S : Finset I) :
    #S*d ≤ (∑ i ∈ S, ∑ j, profile c U x i j) + (shortage U d+12) := by
  have each (i : I) : d ≤ (∑ j, profile c U x i j) + (d-#(U i)) + 1 := by
    have := profile_row c U x i
    omega
  have h := sum_le_sum (s := S) (fun i _ => each i)
  simp only [sum_const,smul_eq_mul,mul_one,sum_add_distrib] at h
  have hz : (∑ i ∈ S, (d-#(U i))) ≤ shortage U d :=
    sum_le_sum_of_subset (subset_univ S)
  have hw : #S ≤ 12 := (card_le_univ _).trans (by simp)
  omega

theorem profile_upper (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (x : V) (a : I) :
    ∑ i, profile c U x i a ≤ d := by
  have hs : ((univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => pool c U x i a) := by
    intro i hi j hj ne
    exact (hu hi hj ne).mono (filter_subset _ _) (filter_subset _ _)
  unfold profile
  rw [← card_biUnion hs,← hc.degree x a]
  apply card_le_card
  intro y hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
  simp only [mem_filter,mem_univ,true_and]
  exact (mem_filter.mp hi).2

private theorem hall_bound {n m t : ℕ} (hn : n ≤ 12) (hm : m < n) (ha : m+t = 12) :
    n*t ≤ (n-m)*48 := by
  have hz : n-m+m = n := Nat.sub_add_cancel hm.le
  have hh := Nat.mul_le_mul_right (n-m) hn
  have hi : n*12 ≤ n*n+36 := by rcases le_or_gt n 6 with h|h <;> nlinarith
  linarith only [hh,hi,congrArg (n * ·) hz,congrArg (n * ·) ha,
    show 1 ≤ n-m by omega]

theorem heavy_profile (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (x : V)
    (hd : shortage U d+12+48*(q-1) < d) :
    ∃ π : I → I, Function.Injective π ∧ ∀ i, q ≤ profile c U x i (π i) := by
  let X := profile c U x
  let P (i : I) : Finset I := {j | q ≤ X i j}
  have hall (S : Finset I) : #S ≤ #(S.biUnion P) := by
    let T := S.biUnion P
    have row (i : I) (hi : i ∈ S) :
        ∑ j, X i j ≤ (∑ j ∈ T, X i j) + #Tᶜ*(q-1) := by
      apply omit_exact
      intro j hj
      by_contra! bad
      exact hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    have high (j : I) : ∑ i ∈ S, X i j ≤ d :=
      (sum_le_sum_of_subset (subset_univ S)).trans (profile_upper hc hu x j)
    have hs := sum_le_sum row
    have ht := sum_le_sum (s := T) fun j _ => high j
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm (s := S) (t := T)] at hs
    rw [sum_const,smul_eq_mul] at ht
    by_contra! bad
    have hm : #T < #S := bad
    have ha : #T + #Tᶜ = 12 := (card_add_card_compl T).trans (by simp)
    have hw : #S ≤ 12 := (card_le_univ _).trans (by simp)
    have h₁ := Nat.mul_le_mul_right (q-1) (hall_bound hw hm ha)
    have h₂ := Nat.mul_lt_mul_of_pos_left hd (show 0 < #S-#T by omega)
    have h₃ := congrArg (· * d) (Nat.sub_add_cancel hm.le)
    have h₄ := Nat.mul_le_mul_right (shortage U d+12) (show 1 ≤ #S-#T by omega)
    have h₅ := profile_lower c U d x S
    change #S*d ≤ (∑ i ∈ S, ∑ j, X i j) + _ at h₅
    linarith only [hs,ht,h₁,h₂,h₃,h₄,h₅]
  obtain ⟨π,hp,he⟩ := (all_card_le_biUnion_card_iff_exists_injective P).mp hall
  exact ⟨π,hp,fun i => (mem_filter.mp (he i)).2⟩

#print axioms heavy_profile
end Bounds811.Twelve
