import ErdosGraph3.StarPlaneLower

/-!
# Pairing the columns with equal exceptional rows

A column can lose one neighbour at a loop, where 2y=x².
Negating the column keeps the exceptional row. In odd
characteristic, r rows suffice to handle up to 2r nonzero
columns. In characteristic two no such row is needed.
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

open Plane
variable {K : Type} [Field K] [Fintype K] {n m k q d N r : ℕ} {A S : Finset K} {P : Finset (Point K)}

def Covers (A S : Finset K) : Prop :=
  0 ∉ A ∧ ∀ x ∈ A, ∀ y : K, y+y = x*x → y ∈ S

lemma pairs (h : (2:K) ≠ 0) (r : ℕ) :
    ∃ A S : Finset K, Covers A S ∧ (∀ x ∈ A, -x ∈ A) ∧ #S ≤ r ∧
      (2*r ≤ #A ∨ #A+1 = Fintype.card K) := by
  induction r with
  | zero => exact ⟨∅,∅,by simp [Covers]⟩
  | succ r ih =>
    obtain ⟨A,S,a,b,c,d⟩ := ih
    by_cases f : #A+1 = Fintype.card K
    · exact ⟨A,S,a,b,c.trans (Nat.le_succ _),.inr f⟩
    obtain ⟨x,_,g⟩ := exists_of_ssubset (show insert 0 A ⊂ univ from
      ssubset_univ_iff.mpr (fun e => f (by
        simpa only [card_insert_of_notMem a.1,card_univ] using congrArg card e)))
    have u : x ≠ 0 := fun t => g (mem_insert.mpr (.inl t))
    have v : x ∉ A := fun t => g (mem_insert.mpr (.inr t))
    have w : -x ∉ A := fun t => v (by simpa using b _ t)
    have z : x ≠ -x := by
      intro i
      exact mul_ne_zero h u (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact i)
    refine ⟨insert x (insert (-x) A),insert (x*x/2) S,⟨?_,?_⟩,?_,?_,.inl ?_⟩
    · simp [u.symm,u,a.1]
    · intro t ht y e
      simp only [mem_insert] at ht ⊢
      rcases ht with rfl|rfl|i
      · exact .inl ((eq_div_iff h).mpr (by rwa [mul_two]))
      · rw [neg_mul_neg] at e
        exact .inl ((eq_div_iff h).mpr (by rwa [mul_two]))
      exact .inr (a.2 _ i _ e)
    · intro t ht
      simp only [mem_insert] at ht ⊢
      rcases ht with rfl|rfl|i
      · exact .inr (.inl rfl)
      · exact .inl (neg_neg _)
      exact .inr (.inr (b t i))
    · exact (card_insert_le ..).trans (by omega)
    rw [card_insert_of_notMem (by simp [z,v]),card_insert_of_notMem w]
    omega

omit [Fintype K] in
lemma zero_of_char (h : (2:K) = 0) (e : 0 ∉ A) : Covers A ∅ := by
  refine ⟨e,?_⟩
  intro x i y a
  rw [← two_mul,h,zero_mul] at a
  exact (e ((eq_zero_of_mul_self_eq_zero a.symm) ▸ i)).elim

lemma choose_columns (a : d < Fintype.card K) (b : d ≤ 2*r ∨ (2:K) = 0) :
    ∃ A S : Finset K, Covers A S ∧ #A = d ∧ #S ≤ r := by
  by_cases c : (2:K) = 0
  · have t : d ≤ #((univ : Finset K).erase 0) := by
      rw [card_erase_of_mem (mem_univ _),card_univ]
      omega
    obtain ⟨A,h,e⟩ := exists_subset_card_eq t
    exact ⟨A,∅,zero_of_char c (fun i => notMem_erase _ _ (h i)),e,by simp⟩
  obtain ⟨A,S,u,_,v,w⟩ := pairs c r
  obtain ⟨B,i,j⟩ := exists_subset_card_eq (show d ≤ #A by
    have := b.resolve_right c
    omega)
  exact ⟨B,S,⟨fun z => u.1 (i z),fun x z => u.2 x (i z)⟩,j,v⟩

#print axioms pairs
#print axioms choose_columns
end Bounds552.Rows
