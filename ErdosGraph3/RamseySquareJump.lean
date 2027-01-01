import ErdosGraph3.RamseySquareProduct

/-!
# Fourth powers at consecutive diagonal entries

Applying the product with each colour in turn yields a fourth
power in one diagonal step. This is a local growth inequality
at fixed uniformity, and gives an explicit product recursion
for larger increments as well.
-/

noncomputable section
namespace Bounds562.Step.Square
open Finset Bounds86
open scoped Classical

variable {V I : Type} {f : V → I} {S T U : Finset V} {D : Finset I}
  {k m n r d e l s : ℕ} {i j : I}

variable {c : Finset V → Bool} {b : Bool}

variable {J : Type} {A : Finset I → Bool} {B : Finset J → Bool}
  {X : Finset (I × J)} {C : Finset (I × J) → Bool}

theorem fourth (p : 5 ≤ r) (x : r ≤ k) (y : r ≤ m)
    (v : (r-2)^2 < k+1) (w : (r-2)^2 < m) :
    (Ramsey r k m - 1)^4 ≤ Ramsey r (k+1) (m+1) - 1 := by
  have a := square p x w
  have b := square p y v
  rw [Two.swap r m (k+1),Two.swap r (m+1) (k+1)] at b
  rw [show 4 = 2*2 by decide,pow_mul]
  exact (Nat.pow_le_pow_left a 2).trans b

theorem diagonal_jump (p : 5 ≤ r) (w : (r-2)^2 < k) :
    (R r k - 1)^4 ≤ R r (k+1) - 1 := by
  have x : r ≤ k := by
    have t := Nat.mul_le_mul_right (r-2) (show 2 ≤ r-2 by omega)
    rw [sq] at w
    omega
  simpa only [diagonal] using fourth p x x (by omega) w

theorem iterate (p : 5 ≤ r) (w : (r-2)^2 < k) (d : ℕ) :
    (R r k - 1)^(4^d) ≤ R r (k+d) - 1 := by
  induction d with
  | zero => simp
  | succ d a =>
    rw [pow_succ,pow_mul,←Nat.add_assoc]
    exact (Nat.pow_le_pow_left a 4).trans (diagonal_jump p (by omega))

theorem concentrated (p : 5 ≤ r) (x : r < k) (w : (r-2)^2 < k)
    (h : ∀ b, Avoid c r k b) (S : Finset V) (v : R r k - 1 < (#S)^2) (b : Bool) :
    ∃ E ⊆ S, #E + 1 = k ∧ MonoOn r c E b := by
  have y := square p (k := k-1) (by omega) w
  rw [show k-1+1 = k by omega,diagonal] at y
  apply Two.nearby x h S _ b
  by_contra! o
  exact v.not_ge ((Nat.pow_le_pow_left (by omega) 2).trans y)

#print axioms fourth
#print axioms diagonal_jump
#print axioms iterate
#print axioms concentrated
end Bounds562.Step.Square
