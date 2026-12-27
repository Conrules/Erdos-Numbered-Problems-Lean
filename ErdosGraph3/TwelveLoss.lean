import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite loss terms in the count for K(3,4)

The arithmetic is in the natural numbers. Truncation at zero
is allowed for every term of the lower estimates.
-/

namespace Bounds811.Twelve

variable {d k l q e : ℕ}

private theorem product_loss {a b x y u v : ℕ} (h : a ≤ x+u) (g : b ≤ y+v) :
    a*b ≤ x*y + u*b + a*v := by
  rcases le_total y b with hy|hy
  · linarith only [Nat.mul_le_mul_left a g,Nat.mul_le_mul_right y h,Nat.mul_le_mul_left u hy]
  linarith only [Nat.mul_le_mul_right b h,Nat.mul_le_mul_left x hy,Nat.zero_le (a*v)]

theorem power_loss (h : d ≤ k+e) (j : ℕ) :
    d^(j+1) ≤ k^(j+1) + (j+1)*e*d^j := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h₁ := product_loss h ih
    rw [pow_succ' d (j+1),pow_succ' k (j+1)]
    simp only [pow_succ' d j] at h₁ ⊢
    linarith only [h₁]

def loss (l e : ℕ) := 120*l*(l+1) + 551*(l+3*e) + 1

theorem outside_loss (hk : d ≤ k+(l+3*e)) (hq : d ≤ 42*q+12*(l+1)) :
    (110*42^3+1)*d^6 ≤ 42^3*
      (10*(11*d - 12*l*(l+1))*k^5 + q^3*k^3 + loss l e*d^5) := by
  have h₁ : 11*d ≤ 11*d - 12*l*(l+1) + 12*l*(l+1) := by omega
  have h₂ := product_loss h₁ (power_loss hk 4)
  have h₃ := product_loss (power_loss hq 2) (power_loss hk 2)
  have h₄ : 3*(12*(l+1)+(l+3*e)) ≤ 42^3*(l+3*e+1) := by omega
  simp only [show 4+1 = 5 by rfl] at h₂
  simp only [show 2+1 = 3 by rfl] at h₃
  unfold loss
  linarith only [h₂,h₃,Nat.mul_le_mul_right (d^5) h₄]

theorem regular_main {w s : ℕ} (hs : 99*d ≤ 100*s) (hw : 7*d ≤ 8*w) :
    111*d^6 ≤ 220*s*w^5 := by
  linarith only [Nat.mul_le_mul hs (Nat.pow_le_pow_left hw 5),Nat.zero_le (d^6)]

#print axioms outside_loss
#print axioms regular_main
end Bounds811.Twelve
