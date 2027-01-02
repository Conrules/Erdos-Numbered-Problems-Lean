import ErdosGraph3.LocalFlagPayment

/-!
# Counting consistent strings with repetition

At the designated length the initial factor is absorbed by
doubling the choice bound. A string may use the same flag
several times.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

theorem recurrence (S : State X) (n : ℕ) :
    #(B.strings S (n+1)) ≤ ∑ f ∈ B.eligible S, #(B.strings (B.update S f) n) := by
  have a : (↑(B.strings S (n+1)) : Set (Fin (n+1) → B.Flag)).MapsTo
      (fun c => c 0) (B.eligible S) := fun _ i => (B.suffix i).1
  rw [card_eq_sum_card_fiberwise a]
  refine sum_le_sum fun f _ => ?_
  apply card_le_card_of_injOn (fun c (i : Fin n) => c i.succ)
  · intro c v
    obtain ⟨u,e⟩ := mem_filter.mp v
    change c 0 = f at e
    rw [← e]
    exact (B.suffix u).2
  intro c u d v e
  funext i
  refine Fin.cases ?_ ?_ i
  · exact (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm
  exact fun j => congrFun e j

theorem count (w : N ≤ 2^L) (v : 0 < Fintype.card B.Flag) (S : State X) (n : ℕ) :
    #(B.strings S n) ≤ choices N L ^ n * weight q L S := by
  induction n generalizing S with
  | zero =>
    refine (card_le_univ _).trans ?_
    simpa using (show 1 ≤ weight q L S from weight_pos _ _ _)
  | succ n ih =>
    refine (B.recurrence S n).trans ((sum_le_sum (fun f _ => ih (B.update S f))).trans ?_)
    rw [← mul_sum,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (B.payment S w v)

theorem total (w : N ≤ 2^L) (v : 0 < Fintype.card B.Flag) (S : State X)
    (l : length q L ≤ m) :
    #(B.strings S m) ≤ (2*choices N L)^m := by
  refine (B.count w v S m).trans ?_
  rw [mul_pow,mul_comm]
  exact Nat.mul_le_mul_right _ ((weight_bound S q (B.size.trans w)).trans
    (Nat.pow_le_pow_right (by decide) l))

end Board

#print axioms Board.recurrence
#print axioms Board.count
#print axioms Board.total
end Bounds667.Flags
