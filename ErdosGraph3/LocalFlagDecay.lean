import ErdosGraph3.LocalFlagScore
import ErdosGraph3.LocalFlagMark

/-!
# Loss on an unmarked extension

Every unmarked eligible flag more than halves many rows of
a single level. One of the dyadic potentials therefore loses
a fixed fraction of its value.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

variable {S : State X} {f : B.Flag}

def cut (S : State X) (f : B.Flag) (T : Finset X) :=
  nbr B.I T f.1.1 \ B.votes S T f.1.2

lemma cut_sub (S : State X) (f : B.Flag) (T : Finset X) :
    B.cut S f T ⊆ T := fun _ u => (mem_nbr.mp (mem_sdiff.mp u).1).1

lemma cut_size (a : f.1.1 ∉ B.poor T) (b : f.1.2 ∉ B.popular S T) :
    #T ≤ 4*q*#(B.cut S f T) := by
  rw [B.poor_mem,not_le] at a
  rw [B.pop_mem,not_le] at b
  have u : nbr B.I T f.1.1 ⊆ B.cut S f T ∪ B.votes S T f.1.2 := by
    intro x i
    by_cases c : x ∈ B.votes S T f.1.2
    · exact mem_union_right _ c
    exact mem_union_left _ (mem_sdiff.mpr ⟨i,c⟩)
  have w := (card_le_card u).trans (card_union_le ..)
  unfold hit at a
  linarith only [a,b,Nat.mul_le_mul_left q w]

lemma half (i : y ∈ B.cut S f T) : 2*#(B.update S f y) < #(S y) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp i
  obtain ⟨t,u⟩ := mem_nbr.mp a
  have v : f.1.2 ∉ B.heavy (S y) := fun g => b (mem_filter.mpr ⟨t,g⟩)
  rw [update,if_pos u]
  exact lt_of_not_ge (mt (B.heavy_mem).mpr v)

theorem decay (w : N ≤ 2^L) (a : f ∈ B.eligible S) (v : f ∉ B.marked S L) :
    ∃ j ∈ range (L+1), remain S j + 1 ≤
      8*q*(L+1) * (remain S j - remain (B.update S f) j) := by
  obtain ⟨j,l,u,b,c⟩ := B.regular w a v
  refine ⟨j,l,?_⟩
  have d := remain_drop (B.update_sub S f) (B.cut_sub S f (level S j))
    fun _ i => B.half i
  have e := B.cut_size b c
  have r := remain_bound S j (B.size.trans w)
  have t : 1 ≤ #(level S j) * (L+1) := Nat.mul_pos (card_pos.mpr u) (Nat.succ_pos _)
  have p : #(B.cut S f (level S j)) ≤ remain S j - remain (B.update S f) j := by omega
  have h := e.trans (Nat.mul_le_mul_left _ p)
  linarith only [t,r,Nat.mul_le_mul_right (L+1) h]

end Board

#print axioms Board.cut_size
#print axioms Board.half
#print axioms Board.decay
end Bounds667.Flags
