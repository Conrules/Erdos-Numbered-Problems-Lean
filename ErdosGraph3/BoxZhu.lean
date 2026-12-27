import ErdosGraph3.BoxRule

/-!
# The cost of the binary expansion of Zhu

For n,m ≥ 1 let Z(n,m) be the number of coordinates produced by
repeatedly replacing m < n by (m+1,2m). Thus Z(n,1) is the
quantity r_n of Zhu, https://arxiv.org/abs/2402.10025 .
We take the splitting recurrence as the definition throughout.
-/

namespace Bounds609.Box

def Z (n m : ℕ) : ℕ :=
  if _h : 0 < m ∧ m < n then Z n (m+1) + Z n (2*m) else 1
termination_by n-m
decreasing_by all_goals omega

variable {n m j : ℕ}

theorem Z_eq (hm : 0 < m) (h : m < n) :
    Z n m = Z n (m+1) + Z n (2*m) := by rw [Z, dif_pos ⟨hm,h⟩]

theorem Z_stop (h : n ≤ m) : Z n m = 1 := by rw [Z,dif_neg (by omega)]

theorem Z_pos (n m : ℕ) : 0 < Z n m := by
  induction h : n-m generalizing m with
  | zero => rw [Z_stop (by omega : n ≤ m)]; decide
  | succ k ih =>
    by_cases hm : 0 < m
    · rw [Z_eq hm (by omega : m < n)]
      have := ih (m := m+1) (by omega)
      omega
    · rw [Z,dif_neg (by omega)]
      decide

theorem Z_succ (n m : ℕ) (hm : 0 < m) : Z n (m+1) ≤ Z n m := by
  rcases lt_or_ge m n with h|h
  · rw [Z_eq hm h]
    omega
  · rw [Z_stop h,Z_stop (by omega : n ≤ m+1)]

theorem Z_anti (n : ℕ) (hm : 0 < m) (h : m ≤ j) : Z n j ≤ Z n m := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (Z_succ n j (by omega)).trans ih

theorem Z_linear (hm : 0 < m) : n ≤ Z n m + m := by
  induction h : n-m generalizing m with
  | zero => omega
  | succ k ih =>
    have := ih (m := m+1) (by omega) (by omega)
    rw [Z_eq hm (by omega : m < n)]
    have := Z_pos n (2*m)
    omega

theorem Z_upper (n : ℕ) (hm : 0 < m) (w : ℕ) :
    Z n m ≤ Z n (m+w) + w*Z n (2*m) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.succ_mul,← add_assoc m]
    rcases lt_or_ge (m+w) n with h|h
    · have hu := Z_anti n (show 0 < 2*m by omega) (show 2*m ≤ 2*(m+w) by omega)
      have he := Z_eq (by omega : 0 < m+w) h
      omega
    · rw [Z_stop (by omega : n ≤ m+w+1)]
      rw [Z_stop h] at ih
      omega

theorem Z_lower (hm : 0 < m) (w : ℕ) (h : m+w ≤ n) :
    Z n (m+w) + w*Z n (2*(m+w)) ≤ Z n m := by
  induction w with
  | zero => simp
  | succ w ih =>
    have h₁ := ih (by omega)
    have he := Z_eq (by omega : 0 < m+w) (by omega : m+w < n)
    have h₂ := Z_anti n (show 0 < 2*(m+w) by omega) (show 2*(m+w) ≤ 2*(m+w+1) by omega)
    rw [Nat.succ_mul,← add_assoc m]
    have h₃ := Nat.mul_le_mul_left w h₂
    omega

theorem Z_head (n k : ℕ) : Z n 1 ≤ 2^k * Z n (1+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Z_upper n (by omega : 0 < 1+k) 1
    have h2 := Z_anti n (by omega : 0 < 1+k+1) (by omega : 1+k+1 ≤ 2*(1+k))
    have ht : Z n (1+k) ≤ 2 * Z n (1+k+1) := by omega
    rw [pow_succ,mul_assoc,← add_assoc 1 k 1]
    exact ih.trans (Nat.mul_le_mul_left _ ht)

theorem ordinary (hn : 0 < n) (hm : 0 < m) : Lift n m (Z n m) := by
  induction h : n-m using Nat.strong_induction_on generalizing m with
  | h k ih =>
    rcases lt_or_ge m n with ht|ht
    · rw [Z_eq hm ht]
      exact Box.split (ih _ (by omega) (by omega) rfl) (ih _ (by omega) (by omega) rfl)
    · rw [Z_stop ht]
      exact leaf hn ht

#print axioms Z_lower
#print axioms ordinary
end Bounds609.Box
