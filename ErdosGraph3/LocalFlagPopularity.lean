import ErdosGraph3.LocalFlagState

/-!
# Popular constraints and low-incidence flags

A constraint is popular if it retains at least half the
available partners on many rows. Double counting the votes
controls the number of such constraints.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

variable {S : State X} {f : B.Flag}

def votes (S : State X) (T : Finset X) (b : X) :=
  T.filter fun y => b ∈ B.heavy (S y)

def popular (S : State X) (T : Finset X) :=
  univ.filter fun b => #T ≤ 4*q*#(B.votes S T b)

lemma pop_mem : y ∈ B.popular S T ↔ #T ≤ 4*q*#(B.votes S T y) := by simp [popular]

lemma totals (S : State X) (T : Finset X) :
    ∑ b, #(B.votes S T b) = ∑ y ∈ T, #(B.heavy (S y)) := by
  have a := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := T) (t := univ) (fun y b => b ∈ B.heavy (S y))
  have t (s : Finset X) : univ.filter (· ∈ s) = s := by ext;simp
  simpa only [bipartiteAbove,bipartiteBelow,votes,t] using a.symm

lemma total_pop (S : State X) (T : Finset X) :
    #(B.popular S T)*#T ≤ 4*q * ∑ y ∈ T, #(B.heavy (S y)) := by
  have a := sum_le_sum (s := B.popular S T) fun _ u => B.pop_mem.mp u
  rw [sum_const,smul_eq_mul,← mul_sum] at a
  rw [← B.totals]
  exact a.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))

theorem few_pop (w : T.Nonempty) (a : T ⊆ level S j) :
    #(B.popular S T)*2^j ≤ 64*N := by
  have h (y : X) (u : y ∈ T) : q*2^j*#(B.heavy (S y)) ≤ 16*N :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (level_mem.mp (a u)))).trans (B.few_heavy _)
  have k := sum_le_sum h
  rw [← mul_sum,sum_const,smul_eq_mul] at k
  exact Nat.le_of_mul_le_mul_right (by
    linarith only [k, Nat.mul_le_mul_right (2^j) (B.total_pop S T)]) (card_pos.mpr w)

theorem poor_edges (T : Finset X) : #(B.edges (B.poor T) T) ≤ 2*N := by
  have b := sum_le_sum (s := B.poor T) fun _ u => B.poor_mem.mp u
  rw [← mul_sum,sum_const,smul_eq_mul] at b
  rw [edges_sum]
  have p : 0 < q := by have := B.base;omega
  exact Nat.le_of_mul_le_mul_left (by
    unfold hit at b
    linarith only [b,B.few_poor T]) p

end Board

#print axioms Board.totals
#print axioms Board.total_pop
#print axioms Board.few_pop
#print axioms Board.poor_edges
end Bounds667.Flags
