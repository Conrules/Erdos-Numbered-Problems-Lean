import ErdosGraph3.BoxQuadratic
import ErdosGraph3.BoxEarlier

/-!
# A certified lower estimate for Zhu's recurrence

The entries below b are filled from right to left. Above b
we can always use the affine lower bound. A fixed-width digit
may wrap around, so we prove only a lower estimate. In particular
a successful numerical comparison does not require trusting an
absence of overflows.
-/

namespace Bounds609.Box.Baseline

def radix : ℕ := 2^80

def digit (p i : ℕ) := (p/radix^i)%radix

def pushCost (v p : ℕ) := v%radix + radix*p

theorem digit_zero (v p : ℕ) : digit (pushCost v p) 0 ≤ v := by
  simp [digit,pushCost,Nat.add_mul_mod_self_left,Nat.mod_le]

theorem digit_step (v p i : ℕ) :
    digit (pushCost v p) (i+1) = digit p i := by
  have hp : 0 < radix := by decide
  unfold digit pushCost
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt (Nat.mod_lt _ hp),zero_add]

def read (n b s p j : ℕ) :=
  if j < b then digit p (j-s) else n-j+1

def scan (n b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let p := scan n b i
    let m := b-(i+1)
    let w := read n b (m+1) p
    pushCost (w (m+1) + w (2*m)) p

variable {n b i : ℕ}

theorem lower (hb : b ≤ n) (hi : i < b) (j : ℕ) (hj : b-i ≤ j) :
    read n b (b-i) (scan n b i) j ≤ Z n j := by
  induction i generalizing j with
  | zero =>
    rw [read,if_neg (by omega)]
    exact Z_affine n (by omega)
  | succ i ih =>
    by_cases he : j < b
    · let m := b-(i+1)
      have hp : 0 < m := by unfold m; omega
      have hh : b-i = m+1 := by unfold m; omega
      have hm : m ≤ j := hj
      rw [read,if_pos he,scan]
      rcases eq_or_lt_of_le hm with h|h
      · subst j
        rw [show m-(b-(i+1)) = 0 by unfold m; omega,Z_eq hp (he.trans_le hb)]
        refine (digit_zero _ _).trans ?_
        have h₁ := ih (by omega) (m+1) (by omega)
        have h₂ := ih (by omega) (2*m) (by omega)
        rw [hh] at h₁ h₂
        exact Nat.add_le_add h₁ h₂
      · rw [show j-(b-(i+1)) = j-(b-i)+1 by omega,digit_step]
        have h₁ := ih (by omega) j (by omega)
        rwa [read,if_pos he] at h₁
    rw [read,if_neg he]
    exact Z_affine n (by omega)

def estimate (n b : ℕ) := read n b 1 (scan n b (b-1)) 1

theorem estimate_le (h : 0 < b) (hb : b ≤ n) : estimate n b ≤ Z n 1 := by
  have he := lower hb (show b-1 < b by omega) 1 (by omega)
  rw [show b-(b-1) = 1 by omega] at he
  exact he

#print axioms estimate_le
end Bounds609.Box.Baseline
