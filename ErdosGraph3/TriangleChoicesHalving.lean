import ErdosGraph3.TriangleChoicesRepeat

/-!
# A binary bound by integer arithmetic

Testing 2^d disjoint supports of size at most d removes at
least half the assignments. The exponent is thus proportional
to the number of tests.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {X Y : Type} [DecidableEq Y]
  {D B : Finset Y} {x y : X} {A Z : Finset X}
  {U : X → Finset Y} {f : X → Finset Y} {d r m n k b w t : ℕ}

lemma fee (m n : ℕ) : (m+n)*m^n ≤ m*(m+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    linarith only [Nat.mul_le_mul_right (m+1) ih,Nat.zero_le (n*m^n)]

lemma halve (w : ℕ) (p : 1 ≤ w) : 2*(w-1)^w ≤ w^w := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w ≠ 0 by omega)
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos m with h|h
  · simp [h]
  apply Nat.le_of_mul_le_mul_left _ h
  linarith only [fee m (m+1),Nat.zero_le (m^(m+1))]

lemma power_cut (h : n * w^(w*b) ≤ k * (w-1)^(w*b)) (p : 1 ≤ w) :
    n * 2^b ≤ k := by
  have j := Nat.pow_le_pow_left (halve w p) b
  rw [mul_pow,← pow_mul,← pow_mul] at j
  apply Nat.le_of_mul_le_mul_right _ (show 0 < w^(w*b) by positivity)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [mul_assoc,mul_comm _ (2^b)]
  exact Nat.mul_le_mul_left k j

theorem Tests.count [Fintype Y] (h : Tests Z U f d t) (a : A ⊆ Z)
    (l : t*2^d*b ≤ #A) :
    #(missed U f A) * 2^b ≤ Fintype.card (Finset Y) := by
  rw [mul_assoc] at l
  exact power_cut (h.repeat_bound a l) (Nat.succ_le_of_lt (by positivity))
#print axioms halve
#print axioms power_cut
#print axioms Tests.count
end Bounds667.Choices
