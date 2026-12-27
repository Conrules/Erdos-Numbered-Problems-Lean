import ErdosGraph3.TwelveBoard
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A permutation of heavy cells

The twelve rows of X index the groups and its columns index the
edge colours at a vertex. Every row has mass at least d−b, and
every column has mass at most d. Entries at least q support a
permutation if 12b+42(q−1) < d. The coefficient 42 comes from
the maximum of i(13−i) for integer i.
-/

namespace Bounds811.Twelve
open Finset
abbrev Mass := I → I → ℕ

structure Margins (X : Mass) (d b : ℕ) : Prop where
  low : ∀ i, d ≤ (∑ j, X i j) + b
  high : ∀ j, ∑ i, X i j ≤ d

variable {X : Mass} {d b q : ℕ}

theorem omit_exact (f : I → ℕ) (T : Finset I) (h : ∀ j, j ∉ T → f j ≤ q) :
    ∑ j, f j ≤ (∑ j ∈ T, f j) + #Tᶜ*q := by
  rw [← sum_add_sum_compl T]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j ∈ Tᶜ, q := sum_le_sum fun j hj => h j (mem_compl.mp hj)
    _ = #Tᶜ*q := by simp

theorem omit_small (f : I → ℕ) (T : Finset I) (h : ∀ j, j ∉ T → f j ≤ q) :
    ∑ j, f j ≤ (∑ j ∈ T, f j) + 12*q :=
  (omit_exact f T h).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))) _)

private theorem hall_size {n m a : ℕ} (hn : n ≤ 12) (hm : m < n) (ha : m+a = 12) :
    n*a ≤ (n-m)*42 := by
  have aux : n*13 ≤ n*n+42 := by
    rcases le_or_gt n 6 with h|h
    · nlinarith
    · nlinarith
  have hw := Nat.mul_le_mul_right (n-m-1) hn
  have hz : n-m-1 + m+1 = n := by omega
  have ht : n-m = (n-m-1)+1 := by omega
  linarith only [ht,hw,aux,congrArg (n * ·) hz,congrArg (n * ·) ha,Nat.zero_le (n-m-1)]

theorem Margins.heavy (h : Margins X d b) (hd : 12*b+42*(q-1) < d) :
    ∃ π : I → I, Function.Injective π ∧ ∀ i, q ≤ X i (π i) := by
  let P (i : I) : Finset I := {j | q ≤ X i j}
  have hall (S : Finset I) : #S ≤ #(S.biUnion P) := by
    let T := S.biUnion P
    have low (i : I) (hi : i ∈ S) : d ≤ (∑ j ∈ T, X i j) + (b+#Tᶜ*(q-1)) := by
      have he : ∀ j, j ∉ T → X i j ≤ q-1 := by
        intro j hj
        by_contra! hg
        exact hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
      have := omit_exact _ _ he
      have := h.low i
      omega
    have high (j : I) : ∑ i ∈ S, X i j ≤ d :=
      (sum_le_sum_of_subset (subset_univ S)).trans (h.high j)
    have hs := sum_le_sum low
    have ht := sum_le_sum (s := T) fun j _ => high j
    rw [sum_add_distrib,sum_const,sum_const,sum_comm] at hs
    rw [sum_const] at ht
    simp at hs ht
    have ws : #S ≤ 12 := (card_le_univ _).trans (by simp)
    by_contra! bad
    have hw : #T < #S := bad
    have hc : #T + #Tᶜ = 12 := (card_add_card_compl T).trans (by simp)
    have ho := hall_size ws hw hc
    have hu : #S ≤ (#S-#T)*12 := by omega
    have hr := Nat.mul_le_mul_right b hu
    have hf := Nat.mul_le_mul_right (q-1) ho
    have hh := Nat.mul_lt_mul_of_pos_left hd (show 0 < #S-#T by omega)
    have he := congrArg (· * d) (Nat.sub_add_cancel hw.le)
    linarith only [hs,ht,hr,hf,hh,he]
  obtain ⟨π,hp,he⟩ := (all_card_le_biUnion_card_iff_exists_injective P).mp hall
  exact ⟨π,hp,fun i => (mem_filter.mp (he i)).2⟩

#print axioms Margins.heavy
end Bounds811.Twelve
