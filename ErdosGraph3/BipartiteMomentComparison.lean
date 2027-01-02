import ErdosGraph3.BipartiteMomentTest

/-!
# Cancellation against the falling factorial

In the product bound, match the last factor on each side.
The product of the two accumulated differences is a positive
remainder once the short part has at least three vertices
and at least two colours are available.
-/

noncomputable section
namespace Bounds558.Moment
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {n k r t s a b m j p q d : ℕ}
  {f : Fin k → ℕ}

def loss (k s : ℕ) := (k-1)*(s+1).choose 2 + s

def fee (k s : ℕ) := (k-1)*(s+1)+1

def extra (k s : ℕ) := fee k s * ((k-1)*(s+1).choose 2)

lemma next_loss (k s : ℕ) : loss k (s+1) = loss k s + fee k s := by
  unfold loss fee
  rw [Nat.choose_succ_succ (s+1) 1,Nat.choose_one_right]
  ring

lemma fee_eq (a : 1 ≤ k) (s : ℕ) : k*(s+1) = s + fee k s := by
  have b : k-1+1 = k := Nat.sub_add_cancel a
  unfold fee
  linarith only [congrArg (fun v => v*(s+1)) b]

lemma account (a : 1 ≤ k) (l : loss k (s+1) ≤ m) :
    (m-k*(s+1))*(m-loss k s) =
      (m-loss k (s+1))*(m-s) + extra k s := by
  let x := m-loss k (s+1)
  let u := (k-1)*(s+1).choose 2
  have h : x+loss k (s+1) = m := Nat.sub_add_cancel l
  rw [next_loss] at h
  have v : x + u + s + fee k s = m := by unfold u;unfold loss at h;omega
  have z : loss k s = u+s := rfl
  change _ = x*(m-s) + fee k s*u
  rw [fee_eq a,show m-(s+fee k s) = x+u by omega,
    show m-loss k s = x+fee k s by omega,show m-s = x+u+fee k s by omega]
  ring

theorem comparison (a : 1 ≤ k) (m s : ℕ) :
    (m-loss k s)*m.descFactorial s ≤ spaced m k (s+1) := by
  induction s with
  | zero => simp [loss,spaced]
  | succ s ih =>
    rcases le_or_gt (loss k (s+1)) m with l|l
    · rw [spaced,Nat.descFactorial_succ]
      refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
      rw [← mul_assoc,← mul_assoc,account a l]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    simp [Nat.sub_eq_zero_of_le l.le]

#print axioms next_loss
#print axioms fee_eq
#print axioms account
#print axioms comparison
end Bounds558.Moment
