import ErdosGraph3.RatioPascalBoundary

/-!
# Two ways of reaching a smaller product threshold

Reaching either of two sides of the rectangle suffices. Its
binomial coefficient counts the possible paths.
-/

noncomputable section
namespace Bounds627.Pascal
open Finset SimpleGraph Real Filter RamseyGaps Bounds627
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

theorem rectangle (h : (s-a)*t ≤ k^2) (g : s*(t-b) ≤ k^2) :
    R (s+1) (t+1) ≤ (a+b).choose a * P k := by
  induction a generalizing b s t with
  | zero => exact base _ _ h
  | succ a ih =>
    induction b generalizing s t with
    | zero => exact base _ _ g
    | succ b jh =>
      cases s with
      | zero => exact base _ _ (by simp)
      | succ s =>
        cases t with
        | zero => exact base _ _ (by simp)
        | succ t =>
          rw [Nat.succ_sub_succ_eq_sub] at h g
          have f := ih (s := s) (t := t+1) (b := b+1) h (by
            rw [Nat.succ_sub_succ_eq_sub]
            exact (Nat.mul_le_mul_right _ (Nat.le_succ s)).trans g)
          have l := jh (s := s+1) (t := t) (by
            rw [Nat.succ_sub_succ_eq_sub]
            exact (Nat.mul_le_mul_left _ (Nat.le_succ t)).trans h) g
          rw [show a+1+(b+1) = a+b+1+1 by omega,Nat.choose_succ_succ,
            show a+b+1 = a+(b+1) by omega,Nat.add_mul]
          rw [show a+1+b = a+(b+1) by omega] at l
          exact (recursion s t).trans (Nat.add_le_add f l)
#print axioms rectangle
end Bounds627.Pascal
