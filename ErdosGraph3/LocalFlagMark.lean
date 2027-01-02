import ErdosGraph3.LocalFlagPopularity

/-!
# Counting extensions with a marked flag

Group the eligible flags by the number of permissible first
coordinates. The number of marked flags is linear in N for
each dyadic class.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

variable {S : State X} {f : B.Flag}

def chosen (S : State X) (j : ℕ) :=
  ((B.popular S (level S j)) ∩ level S j).filter (fun b => #(S b) < 2^(j+1))

def cheap (S : State X) (j : ℕ) :=
  B.edges (B.poor (level S j)) (level S j) ∪
  (B.chosen S j).biUnion fun b => S b ×ˢ ({b} : Finset X)

def marked (S : State X) (L : ℕ) :=
  univ.filter fun f : B.Flag => f.val ∈ (range (L+1)).biUnion (B.cheap S)

theorem chosen_le (S : State X) (j : ℕ) :
    #(B.chosen S j) * 2^j ≤ 64*N := by
  rcases (level S j).eq_empty_or_nonempty with u|u
  · simp [chosen,u]
  have v : B.chosen S j ⊆ B.popular S (level S j) :=
    (filter_subset _ _).trans inter_subset_left
  exact (Nat.mul_le_mul_right _ (card_le_card v)).trans (B.few_pop u Subset.rfl)

theorem cheap_le (S : State X) (j : ℕ) : #(B.cheap S j) ≤ 130*N := by
  have h (b : X) (u : b ∈ B.chosen S j) :
      #(S b ×ˢ ({b} : Finset X)) ≤ 2^(j+1) := by
    rw [card_product,card_singleton,mul_one]
    exact (mem_filter.mp u).2.le
  have v := sum_le_sum h
  rw [sum_const,smul_eq_mul,pow_succ] at v
  unfold cheap
  refine (card_union_le ..).trans ((Nat.add_le_add (B.poor_edges _)
    (card_biUnion_le.trans v)).trans ?_)
  linarith only [B.chosen_le S j]

theorem marked_le (S : State X) (L : ℕ) : #(B.marked S L) ≤ 130*N*(L+1) := by
  have t := sum_le_sum (s := range (L+1)) fun j _ => B.cheap_le S j
  rw [sum_const,smul_eq_mul,card_range,mul_comm] at t
  refine le_trans ?_ (card_biUnion_le.trans t)
  exact card_le_card_of_injOn Subtype.val (fun _ u => (mem_filter.mp u).2)
    (Subtype.val_injective.injOn)

theorem regular (w : N ≤ 2^L) (a : f ∈ B.eligible S) (v : f ∉ B.marked S L) :
    ∃ j ∈ range (L+1), (level S j).Nonempty ∧
      f.1.1 ∉ B.poor (level S j) ∧ f.1.2 ∉ B.popular S (level S j) := by
  obtain ⟨j,r,t,u⟩ := B.dyadic w a
  have b : f.val ∉ B.cheap S j :=
    fun e => v (mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨j,r,e⟩⟩)
  refine ⟨j,r,⟨_,t⟩,fun e => b (mem_union_left _ ?_),fun e => b (mem_union_right _ ?_)⟩
  · exact (B.mem_edges).mpr ⟨e,t,f.property⟩
  exact mem_biUnion.mpr ⟨f.1.2,mem_filter.mpr ⟨mem_inter.mpr ⟨e,t⟩,u⟩,
    mem_product.mpr ⟨B.eligible_mem.mp a,mem_singleton_self _⟩⟩

end Board

#print axioms Board.chosen_le
#print axioms Board.cheap_le
#print axioms Board.marked_le
#print axioms Board.regular
end Bounds667.Flags
