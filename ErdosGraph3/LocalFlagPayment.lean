import ErdosGraph3.LocalFlagCharge

/-!
# The weighted recursion at a single position

The marked choices cost at most one unit of the parent
weight each. All other children together cost at most one
additional unit. The remaining suffix is valid in the updated state.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

variable {S : State X} {f : B.Flag}

theorem payment (S : State X) (w : N ≤ 2^L) (v : 0 < Fintype.card B.Flag) :
    ∑ f ∈ B.eligible S, weight q L (B.update S f) ≤ choices N L * weight q L S := by
  let C := (B.eligible S).filter (· ∈ B.marked S L)
  let D := (B.eligible S).filter (· ∉ B.marked S L)
  have a : ∑ f ∈ C, weight q L (B.update S f) ≤ 130*N*(L+1) * weight q L S := by
    have j := sum_le_sum (s := C) fun f _ => weight_le q L (B.update_sub S f)
    have b : C ⊆ B.marked S L := fun _ i => (mem_filter.mp i).2
    rw [sum_const,smul_eq_mul] at j
    exact j.trans (Nat.mul_le_mul_right _ ((card_le_card b).trans (B.marked_le S L)))
  have b : ∑ f ∈ D, weight q L (B.update S f) ≤ weight q L S := by
    have j := sum_le_sum (s := D) fun f u =>
      B.charge w (mem_filter.mp u).1 (mem_filter.mp u).2
    rw [sum_const,smul_eq_mul,← mul_sum] at j
    exact Nat.le_of_mul_le_mul_left (j.trans (Nat.mul_le_mul_right _ (card_le_univ D))) v
  rw [← sum_filter_add_sum_filter_not _ (· ∈ B.marked S L),choices,add_mul,one_mul]
  exact Nat.add_le_add a b

/-- Ordered independence condition, including any restrictions
already stored before reading the tuple. -/
def Valid (S : State X) (c : Fin n → B.Flag) :=
  (∀ i, c i ∈ B.eligible S) ∧
    ∀ i j, i < j → B.I (c i).1.1 (c j).1.2 → B.I (c j).1.1 (c i).1.2

def strings (S : State X) (n : ℕ) := univ.filter (B.Valid (n := n) S)

lemma strings_mem {c : Fin n → B.Flag} : c ∈ B.strings S n ↔ B.Valid S c := by
  simp [strings]

theorem suffix {c : Fin (n+1) → B.Flag} (w : c ∈ B.strings S (n+1)) :
    c 0 ∈ B.eligible S ∧ (fun i : Fin n => c i.succ) ∈ B.strings (B.update S (c 0)) n := by
  obtain ⟨a,b⟩ := B.strings_mem.mp w
  refine ⟨a 0,B.strings_mem.mpr ⟨?_,fun i j u => b i.succ j.succ (Fin.succ_lt_succ_iff.mpr u)⟩⟩
  intro i
  exact B.eligible_mem.mpr (B.update_mem.mpr ⟨B.eligible_mem.mp (a i.succ),
    b 0 i.succ (Fin.succ_pos i)⟩)

end Board

#print axioms Board.payment
#print axioms Board.suffix
end Bounds667.Flags
