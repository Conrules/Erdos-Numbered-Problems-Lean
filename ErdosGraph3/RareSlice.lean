import ErdosGraph3.RareLoad

/-!
# Cutting on a real-valued threshold

Any subset of a red neighbourhood inside S can use the book budget
of its centre in S. The cutoff is real, avoiding repeated rounding.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}

lemma internal (sub : U ⊆ S) (hu : ∀ y ∈ U, G.Adj x y) :
    ∑ y ∈ U, deg G U y * (deg G U y - 1) ≤ weight G S x := by
  unfold weight
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros; omega))
  apply sum_le_sum
  intro y hy
  let T := near G U y
  calc
    _ = ∑ _a ∈ T, (#T - 1) := by simp [T,deg]
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, (if Book G x y a b then 1 else 0 : ℕ) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show T ⊆ S from near_subset.trans sub)
        (by intros; omega))
      apply sum_le_sum
      intro a ha
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show T.erase a ⊆ S from (erase_subset _ _).trans (near_subset.trans sub))
        (by intros; omega))
      have e : #T - 1 = ∑ _b ∈ T.erase a, 1 := by simp [card_erase_of_mem ha]
      rw [e]
      apply sum_le_sum
      intro b hb
      have ab := mem_erase.mp hb
      have aa := mem_near.mp ha
      have bb := mem_near.mp ab.2
      have book : Book G x y a b :=
        ⟨hu _ hy,Ne.symm ab.1,hu _ aa.1,aa.2,hu _ bb.1,bb.2⟩
      rw [if_pos book]

lemma half (U : Finset V) (f : V → ℕ) (mp : 0 < X)
    (cost : 2 * (∑ x ∈ U, f x : ℕ) ≤ (#U:ℝ)*X) :
    #U ≤ 2 * #(U.filter (fun x => (f x:ℝ) ≤ X)) := by
  let T := U.filter (fun x => ¬ (f x:ℝ) ≤ X)
  have exp : (#T:ℝ)*X ≤ (∑ x ∈ U, f x : ℕ) := by
    calc
      _ = ∑ _x ∈ T, X := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, (f x:ℝ) := sum_le_sum (fun _ hx => (lt_of_not_ge (mem_filter.mp hx).2).le)
      _ ≤ _ := by
        exact_mod_cast (show ∑ x ∈ T, f x ≤ ∑ x ∈ U, f x from
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega))
  have a : 2*(#T:ℝ) ≤ #U := by
    apply le_of_mul_le_mul_right _ mp
    linarith only [exp,cost]
  have part : #(U.filter (fun x => (f x:ℝ) ≤ X)) + #T = #U :=
    card_filter_add_card_filter_not _
  have b : 2*#T ≤ #U := by exact_mod_cast a
  omega

#print axioms internal
#print axioms half
end Bounds567.Packing.Rare
