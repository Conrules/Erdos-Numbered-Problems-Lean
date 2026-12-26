import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact inner products for the five-vertex certificates

A row is a 144-vector of signed integers. Its source literal consists
of 144 blocks of 23 bits, with an offset of 2^22. To evaluate a dot
product, spread the blocks out to 64 bits, reversing the second row.
Only the middle coefficient is needed. Even the sum of *all* products
of blocks fits in 64 bits, so no carry can affect that coefficient.
The proof below works for arbitrary input literals.
-/

namespace Bounds811.Five.Pack
open Finset

def length : ℕ := 144
def base : ℕ := 18446744073709551616
def limit : ℕ := 8388608
def bias : ℕ := 4194304

def block (x i : ℕ) : ℕ := (x >>> (23*i)) % limit
def coord (x i : ℕ) : ℤ := (block x i : ℤ) - bias

def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n <;> simp_all [accum,sum_range_succ]

def fore (x : ℕ) := accum (fun i => block x i * base^i) length
def back (x : ℕ) := accum (fun i => block x i * base^(143-i)) length
def mass (x : ℕ) := accum (block x) length

private def lo (x y i j : ℕ) :=
  if i < j then block x i * block y j * base^(i + (143-j)) else 0

private def hi (x y i j : ℕ) :=
  if j < i then block x i * block y j * base^(i-j-1) else 0

private theorem term (x y i j : ℕ) (hj : j < length) :
    block x i * base^i * (block y j * base^(143-j)) =
      lo x y i j + base^143 *
        ((if i = j then block x i * block y j else 0) + base * hi x y i j) := by
  change j < 144 at hj
  rw [mul_mul_mul_comm, ← pow_add]
  unfold lo hi
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · rw [show i+(143-i) = 143 by omega]
    simp [mul_comm]
  · rw [show i+(143-j) = 143+(1+(i-j-1)) by omega, pow_add, pow_add, pow_one]
    simp only [if_pos h, if_neg (not_lt.mpr h.le), if_neg h.ne.symm, zero_add]
    ac_rfl

private theorem low_bound (x y i j : ℕ) (hj : j ∈ range length) :
    lo x y i j ≤ limit^2 * base^142 := by
  change j ∈ range 144 at hj
  have a := mem_range.mp hj
  unfold lo
  split
  · refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [sq]
    exact Nat.mul_le_mul (Nat.mod_lt _ (by decide : 0 < limit)).le
      (Nat.mod_lt _ (by decide : 0 < limit)).le
  · exact Nat.zero_le _

private theorem low_sum (x y : ℕ) :
    ∑ i ∈ range length, ∑ j ∈ range length, lo x y i j < base^143 := by
  refine lt_of_le_of_lt (sum_le_sum (s := range length) fun i _ =>
    sum_le_sum (s := range length) fun j hj => low_bound x y i j hj) ?_
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  decide +kernel

private theorem middle_bound (x y : ℕ) :
    ∑ i ∈ range length, block x i * block y i < base := by
  have h : ∀ i, block x i * block y i ≤ limit * limit := fun i =>
    Nat.mul_le_mul (Nat.mod_lt _ (by decide : 0 < limit)).le
      (Nat.mod_lt _ (by decide : 0 < limit)).le
  refine lt_of_le_of_lt (sum_le_sum fun i _ => h i) ?_
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  decide

private theorem middle (x y : ℕ) :
    (fore x * back y / base^143) % base =
      ∑ i ∈ range length, block x i * block y i := by
  have id : fore x * back y =
      (∑ i ∈ range length, ∑ j ∈ range length, lo x y i j) + base^143 *
        ((∑ i ∈ range length, block x i * block y i) +
        base * ∑ i ∈ range length, ∑ j ∈ range length, hi x y i j) := by
    rw [fore,back,accum_eq,accum_eq,sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi' => ?_
    have ee : block x i * block y i =
        ∑ j ∈ range length, if i = j then block x i * block y j else 0 := by
      rw [sum_ite_eq,if_pos hi']
    rw [ee]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j h => term x y i j (mem_range.mp h)
  rw [id,Nat.add_mul_div_left _ _ (by decide : 0 < base^143),
    Nat.div_eq_of_lt (low_sum x y),zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (middle_bound x y)]

def dot (x y : ℕ) : ℤ :=
  (((fore x * back y / base^143) % base : ℕ) : ℤ) +
  (length:ℤ)*bias^2 - (bias:ℤ)*((mass x:ℤ)+mass y)

theorem dot_eq (x y : ℕ) :
    dot x y = ∑ i ∈ range length, coord x i * coord y i := by
  unfold dot mass
  rw [middle,accum_eq,accum_eq]
  have eq : (length:ℤ)*bias^2 = ∑ _i ∈ range length, (bias:ℤ)^2 := by
    simp
  rw [eq]
  simp only [Nat.cast_sum,Nat.cast_mul, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold coord
  ring

#print axioms dot_eq
end Bounds811.Five.Pack
