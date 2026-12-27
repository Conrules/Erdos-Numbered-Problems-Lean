import ErdosGraph3.BoxDouble
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing the costs of slightly shorter boxes

Take a grid of L+1 terminal lengths with spacing h.
The grid lies above 15n/16. The root costs on the grid
are bounded by a geometric series, using the block estimate
for each consecutive pair. Below the grid the sum obeys the
ordinary splitting recurrence.
-/

namespace Bounds609.Box

open Finset
variable {n L B h m : ℕ}

def grid (n L h m : ℕ) : ℕ :=
  ∑ i ∈ range (L+1), Z (n-i*h) m

theorem grid_zero (n L h m : ℕ) : Z n m ≤ grid n L h m := by
  have hs := single_le_sum (f := fun i => Z (n-i*h) m)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < L+1 by omega))
  simpa [grid] using hs

theorem grid_split (hp : 16*L*h ≤ n) (hm : 0 < m) (hu : 8*m ≤ 7*n) :
    grid n L h m = grid n L h (m+1) + grid n L h (2*m) := by
  unfold grid
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [mul_assoc] at hp
  have := Nat.mul_le_mul_right h (show i ≤ L by omega)
  exact Z_eq hm (by omega)

theorem track (hb : 3 ≤ B) (hn : 2^(20*B+1) ≤ n)
    (hs : n ≤ B*h) (hp : 16*L*h ≤ n) :
    grid n L h 1 + Z (n-L*h) 1 ≤ 2*Z n 1 := by
  induction L with
  | zero => simp [grid,two_mul]
  | succ L ih =>
    have hle : L*h ≤ (L+1)*h := Nat.mul_le_mul_right _ (Nat.le_succ _)
    rw [mul_assoc] at hp
    have hu := ih (by rw [mul_assoc]; omega)
    have hr : n-(L+1)*h+h = n-L*h := by simp only [Nat.succ_mul] at *; omega
    have hw : 2^(20*B) ≤ n-(L+1)*h := by rw [pow_succ] at hn; omega
    have hx : 4*B^2 ≤ 2^(20*B) := by
      rw [show 20*B = 10*B*2 by omega,pow_mul,sq]
      have := linear_pow (10*B)
      nlinarith
    have he : (B+1)*(n-(L+1)*h) ≤ B*(n-L*h) := by
      rw [← hr,mul_add,add_mul,one_mul]
      omega
    have hd := doubling hb hw (hx.trans hw) he (by decide : 0 < 1) (by nlinarith)
    unfold grid at *
    rw [sum_range_succ]
    omega

theorem grid_exists (hl : 5 ≤ L) (hn : 2^(320*L+21) ≤ n) :
    ∃ h, 16*L*h ≤ n ∧ grid n L h 1 ≤ 2*Z n 1 := by
  let B := 16*L+1
  have hb : 3 ≤ B := by unfold B; omega
  have hp : 0 < B := by omega
  have ht : 2^(20*B+1) ≤ n := by
    rw [show 20*B+1 = 320*L+21 by unfold B; omega]
    exact hn
  have hq : B ≤ n/B := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    apply le_trans _ ht
    have hu := Nat.pow_le_pow_left (linear_pow B) 2
    rw [← pow_mul] at hu
    exact le_trans (by nlinarith : B*B ≤ (B+1)^2)
      (hu.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  let h := n/B + 1
  have hs : n ≤ B*h := by
    rw [mul_comm]
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _))
  have ha : 16*L*h ≤ n := by
    have h₁ := Nat.div_mul_le_self n B
    have hh : 16*L*h+h = n/B*B+B := by
      rw [← add_one_mul,show 16*L+1 = B by rfl,mul_comm]
      exact Nat.succ_mul _ _
    unfold h at *
    omega
  exact ⟨h,ha,(Nat.le_add_right _ _).trans (track hb ht hs ha)⟩

#print axioms grid_exists
end Bounds609.Box
