import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary prefixes for expansions of odd-cycle codes

A running difference of two binary counts hits each intermediate
level on a step where the first word has bit 0 and the second bit 1.
-/

namespace Bounds609.Box
open Finset
abbrev Bits (n : ℕ) := Fin n → Bool
def val (b : Bool) : ℤ := if b then 1 else 0
variable {n : ℕ} (b c : Bits n)

def pre : ℕ → ℤ
  | 0 => 0
  | i+1 => pre i + if h : i < n then val (b ⟨i,h⟩) else 0

def count := pre b n

@[simp] theorem pre_zero : pre b 0 = 0 := rfl

theorem step (i : Fin n) : pre b (i.val+1) = pre b i.val + val (b i) := by
  rw [pre,dif_pos i.isLt]

theorem val_range (x : Bool) : 0 ≤ val x ∧ val x ≤ 1 := by cases x <;> decide

theorem pre_range (k : ℕ) : 0 ≤ pre b k ∧ pre b k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pre]
    split
    next h => have := val_range (b ⟨k,h⟩); omega
    · omega

theorem count_range : 0 ≤ count b ∧ count b ≤ n := pre_range b n

theorem pre_suffix (i : Fin n) :
    0 ≤ count b - pre b i.val - val (b i) ∧
    count b - pre b i.val - val (b i) ≤ (n:ℤ) - 1 - i.val := by
  have h (k : ℕ) (hk : i.val+1 ≤ k) :
      0 ≤ pre b k - pre b (i.val+1) ∧ pre b k - pre b (i.val+1) ≤ (k:ℤ)-1-i.val := by
    induction k, hk using Nat.le_induction with
    | base => omega
    | succ k _ ih =>
      rw [pre]
      split
      next h => have := val_range (b ⟨k,h⟩); omega
      · omega
  have ht := h n i.isLt
  rw [step] at ht
  unfold count
  omega

theorem cross {v : ℤ} (hv : 0 ≤ v) (hv' : v < count c - count b) :
    ∃ i : Fin n, pre c i.val - pre b i.val = v ∧ b i = false ∧ c i = true := by
  have h (k : ℕ) (hk : k ≤ n) (ht : v < pre c k - pre b k) :
      ∃ i : Fin n, pre c i.val - pre b i.val = v ∧ b i = false ∧ c i = true := by
    induction k with
    | zero => simp at ht; omega
    | succ k ih =>
      by_cases hq : v < pre c k - pre b k
      · exact ih (by omega) hq
      let i : Fin n := ⟨k,hk⟩
      rw [step c i,step b i] at ht
      refine ⟨i,?_⟩
      change ¬ v < pre c i.val - pre b i.val at hq
      cases hb : b i <;> cases hc : c i <;> simp [hb,hc,val] at ht ⊢ <;> omega
  exact h n le_rfl hv'

theorem diff (h : b ≠ c) :
    ∃ i : Fin n, pre c i.val = pre b i.val ∧ b i ≠ c i := by
  classical
  let D := univ.filter fun i => b i ≠ c i
  have he : D.Nonempty := by
    by_contra! ha
    apply h
    ext i
    by_contra hi
    have hn : i ∈ D := mem_filter.mpr ⟨mem_univ _,hi⟩
    simp [ha] at hn
  obtain ⟨i,hi,hmin⟩ := exists_min_image D Fin.val he
  refine ⟨i,?_,(mem_filter.mp hi).2⟩
  have hp (k : ℕ) (hk : k ≤ i.val) : pre c k = pre b k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let j : Fin n := ⟨k,by omega⟩
      have hn : b j = c j := by
        by_contra hh
        have hle : i.val ≤ k := hmin j (mem_filter.mpr ⟨mem_univ _,hh⟩)
        omega
      rw [step b j,step c j,hn,show pre c j.val = pre b j.val from ih (by omega)]
  exact hp _ le_rfl

#print axioms cross
#print axioms diff
end Bounds609.Box
