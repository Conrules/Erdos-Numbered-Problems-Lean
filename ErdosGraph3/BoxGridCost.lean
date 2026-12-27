import ErdosGraph3.BoxAverage
import ErdosGraph3.BoxQuadratic

/-!
# Paying for one terminal box from a grid of ordinary costs

The affine part of the estimate is paid for by all the terms.
The quadratic part is paid for by a prefix of length at least
L/t, where t is the chosen jump size. On this prefix the gap
n−2m decreases by at most one eighth.
-/

namespace Bounds609.Box
open Finset

variable {n L h m t r : ℕ}

theorem jump_size (hl : 5 ≤ L) (hr : 8*r ≤ n) :
    ∃ t, 5 ≤ t ∧ t ≤ L ∧ (t+3)*r ≤ n ∧ (L = t ∨ n ≤ 2*t*r) := by
  by_cases hs : (L+3)*r ≤ n
  · exact ⟨L,hl,le_rfl,hs,Or.inl rfl⟩
  have hp : 0 < r := by
    by_contra! hu
    rw [show r = 0 by omega,mul_zero] at hs
    omega
  let t := n/r-3
  have ha : 8 ≤ n/r := (Nat.le_div_iff_mul_le hp).mpr hr
  have hb : n/r < L+3 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
  have hc : t+3 = n/r := by unfold t; omega
  refine ⟨t,by omega,by omega,by rw [hc]; exact Nat.div_mul_le_self _ _,Or.inr ?_⟩
  exact (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _))).trans
    (Nat.mul_le_mul_right _ (by omega))

theorem grid_prefix (hp : 16*L*h ≤ n) (ht : 5 ≤ t) (hs : L = t ∨ n ≤ 2*t*r) :
    ∃ b, b ≤ L+1 ∧ L ≤ t*b ∧ ∀ j < b, 8*(j*h) ≤ r := by
  rcases hs with he|he
  · exact ⟨1,by omega,by omega,by intro j hj; simp [show j = 0 by omega]⟩
  have hpos : 0 < t := by omega
  refine ⟨L/t+1,Nat.succ_le_succ (Nat.div_le_self _ _),?_,?_⟩
  · rw [mul_comm]
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _))
  intro j hj
  have hl : j*t ≤ L := (Nat.le_div_iff_mul_le hpos).mp (by omega)
  apply Nat.le_of_mul_le_mul_left _ hpos
  linarith only [hp,he,Nat.mul_le_mul_right h hl]

theorem grid_quadratic (hp : 16*L*h ≤ n) (ht : 5 ≤ t)
    (hs : L = t ∨ n ≤ 2*t*(n-2*m)) :
    L*(n-2*m)^2 ≤ 2*t*∑ i ∈ range (L+1), (n-i*h-2*m)^2 := by
  obtain ⟨b,hb,hg,hh⟩ := grid_prefix hp ht hs
  calc
    _ ≤ t*b*(n-2*m)^2 := Nat.mul_le_mul_right _ hg
    _ = t*∑ _i ∈ range b, (n-2*m)^2 := by simp [mul_assoc]
    _ ≤ t*∑ i ∈ range b, 2*(n-i*h-2*m)^2 := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro i hi
      have := hh i (mem_range.mp hi)
      have he := Nat.pow_le_pow_left (show 7*(n-2*m) ≤ 8*(n-i*h-2*m) by omega) 2
      nlinarith
    _ = 2*t*∑ i ∈ range b, (n-i*h-2*m)^2 := by rw [← mul_sum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_mono hb))

theorem grid_affine (hp : 16*L*h ≤ n) (ha : 7*n ≤ 16*m) (hu : 8*m ≤ 7*n) :
    L*(n-m+1+(n-2*m)) ≤ 2*∑ i ∈ range (L+1), (n-i*h-m+1) := by
  calc
    _ ≤ (L+1)*(n-m+1+(n-2*m)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = ∑ _i ∈ range (L+1), (n-m+1+(n-2*m)) := by simp
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have := Nat.mul_le_mul_right h (show i ≤ L by exact Nat.le_of_lt_succ (mem_range.mp hi))
      rw [mul_assoc] at hp
      omega

#print axioms grid_quadratic
#print axioms grid_affine
end Bounds609.Box
