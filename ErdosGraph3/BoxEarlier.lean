import ErdosGraph3.BoxSaving
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Comparison with the single-auxiliary recurrence

The earlier rule below includes both the two-coordinate expansion
of Zhu and the recurrence in Theorem 2.4 of Tejasvi Singh Tomar,
https://aixiv.online/pdf/2612.07814 . In the latter branch we even
allow any nonnegative cost for the last auxiliary side. This makes
the lower bound on the earlier costs independent of that formula.
The shift by one follows the observation after Theorem 2.4 there.
The comparison concerns those recursions, not arbitrary colourings.
-/

namespace Bounds609.Box

theorem Z_many (n m t : ℕ) :
    Z n (m+1) ≤ Z n (m+t+1) + ∑ j : Fin t, Z n (2*m+2*j.val+1+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    have hh := Z_upper n (show 0 < m+t+1 by omega) 1
    rw [one_mul,show 2*(m+t+1) = 2*m+2*t+1+1 by omega] at hh
    rw [show m+(t+1)+1 = m+t+1+1 by omega]
    omega

inductive Earlier (n : ℕ) : ℕ → ℕ → Prop
  | stop {m} (h : n ≤ m) : Earlier n m 1
  | two {m x y} (h : Earlier n (m+1) x) (g : Earlier n (2*m) y) : Earlier n m (x+y)
  | many {m t x} (y : Fin t → ℕ) (extra : ℕ) (h : Earlier n (m+t) x)
      (g : ∀ j, Earlier n (2*m+2*j.val+1) (y j)) :
      Earlier n m (x + (∑ j, y j) + extra)

theorem Earlier.shift {n m k : ℕ} (h : Earlier n m k) : Z n (m+1) ≤ k := by
  induction h with
  | @stop m h => exact (Z_stop (show n ≤ m+1 by omega)).le
  | @two m x y _ _ ih ig =>
    have hs := Z_upper n (show 0 < m+1 by omega) 1
    have hg := Z_anti n (show 0 < 2*m+1 by omega)
      (show 2*m+1 ≤ 2*(m+1) by omega)
    rw [one_mul] at hs
    omega
  | @many m t x y e _ _ ih ig =>
    have hs := Z_many n m t
    exact (hs.trans (Nat.add_le_add ih (Finset.sum_le_sum (fun j _ => ig j)))).trans
      (Nat.le_add_right _ _)

theorem Earlier.half {n k : ℕ} (h : Earlier n 1 k) : Z n 1 ≤ 2*k := by
  have hu := Z_upper n (by decide : 0 < 1) 1
  norm_num at hu
  have hh : Z n 2 ≤ k := h.shift
  omega

theorem versus_earlier (A : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ d, Lift n 1 d ∧ ∀ k, Earlier n 1 k → A*d ≤ k := by
  obtain ⟨N,hN⟩ := saving (2*A)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨d,hd,hu⟩ := hN _ hn
  refine ⟨d,hd,?_⟩
  intro k hk
  have := hu.trans hk.half
  rw [mul_assoc] at this
  omega

#print axioms Earlier.shift
#print axioms versus_earlier
end Bounds609.Box
