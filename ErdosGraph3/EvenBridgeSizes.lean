import ErdosGraph3.EvenBridgeCover

/-!
# Base sizes from odd powers of two

For any sufficiently large n select the largest base
size q³ at most 2n with q = 2^(2i+1). Its successor is
64 times as large.
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

open Filter Real
open scoped Topology

def size (i : ℕ) : ℕ := (2^(2*i+1))^3

lemma size_step (i : ℕ) : size (i+1) = 64*size i := by
  rw [size,size,show 2*(i+1)+1 = 2+(2*i+1) by omega,pow_add,mul_pow,show ((2:ℕ)^2)^3 = 64 by decide]

lemma index_lt (i : ℕ) : i < 2^(2*i+1) :=
  (Nat.lt_two_pow_self : i < 2^i).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

lemma index_le (i : ℕ) : i ≤ size i :=
  (index_lt i).le.trans (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _)

lemma consecutive (v : size N ≤ 2*n) :
    ∃ i : ℕ, N ≤ i ∧ size i ≤ 2*n ∧ n < 32*size i := by
  have h : ∃ i, N ≤ i ∧ 2*n < size i :=
    ⟨N+2*n+1,by omega,lt_of_lt_of_le (by omega) (index_le _)⟩
  obtain ⟨u,w⟩ := Nat.find_spec h
  have j : N < Nat.find h := by
    by_contra! b
    rw [le_antisymm b u] at w
    omega
  let i := Nat.find h - 1
  have m : i + 1 = Nat.find h := by unfold i; omega
  have t : ¬(N ≤ i ∧ 2*n < size i) := Nat.find_min h (by omega : i < Nat.find h)
  rw [← m,size_step] at w
  exact ⟨i,by omega,by omega,by omega⟩
#print axioms size_step
#print axioms index_le
#print axioms consecutive
end Bounds555.Bridge
