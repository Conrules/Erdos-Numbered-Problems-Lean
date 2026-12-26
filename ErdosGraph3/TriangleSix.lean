import ErdosGraph3.TriangleColor
import ErdosGraph3.TriangleExpand

/-!
# The six-colour threshold cannot stabilize before order 92

Davis and contributors give the eventual value
floor(n²/4) - 6n + 1 from n = 372. We use only their idea for
the base graph of a seven-colour construction. Here we return
to six colours and extend two disjoint independent sets directly.
None of the upper bounds is used as a hypothesis.
https://itsdavis.com/solved-conjectures/results/erdos-1011/
https://www.erdosproblems.com/1011
-/

namespace Bounds1011

open Base

variable {n m : ℕ}

theorem six_expand (a b : ℕ) (hn : 43+a+b = n)
    (hm : m ∈ thresholds 6 n) : 223 + a*9 + b*20 + a*b < m :=
  Expand.lower G X Y a b free six left right disj (by simpa [V] using hn)
    (e := 223) pairs nx ny hm

/-- A linear witness, useful before balancing becomes possible. -/
theorem six_linear (hn : 43 ≤ n) (hm : m ∈ thresholds 6 n) :
    224 + 20*(n-43) ≤ m := by
  have h := six_expand 0 (n-43) (by omega : 43 + 0 + (n-43) = n) hm
  omega

/-- For n at least 53 we have f₆(n) ≥ floor(n²/4) - 7n + 93. -/
theorem six_balanced (hn : 53 ≤ n) (hm : m ∈ thresholds 6 n) :
    n^2/4 + 93 ≤ m + 7*n := by
  obtain ⟨a, h | h⟩ : ∃ a, n = 43 + a + (a+10) ∨ n = 43 + a + (a+11) :=
    ⟨(n-53)/2, by omega⟩
  · have he := six_expand a (a+10) h.symm hm
    rw [h]
    ring_nf at he ⊢
    omega
  · have he := six_expand a (a+11) h.symm hm
    rw [h]
    ring_nf at he ⊢
    omega

def eventualSix (n : ℕ) := n^2/4 - 6*n + 1

theorem six_gap (hn : 53 ≤ n) (hm : m ∈ thresholds 6 n) :
    eventualSix n + 92 ≤ m + n := by
  have h := six_balanced hn hm
  have hv := Nat.mul_le_mul_right n (show 24 ≤ n by omega)
  unfold eventualSix
  rw [pow_two] at h ⊢
  omega

/-- The eventual expression is too small at every order from 43 to 91. -/
theorem six_failure (hl : 43 ≤ n) (hu : n ≤ 91) : eventualSix n ∉ thresholds 6 n := by
  intro hm
  by_cases hn : 53 ≤ n
  · have := six_gap hn hm
    omega
  have hb : ∀ x : Fin 53, 43 ≤ x.val → eventualSix x.val < 224 + 20*(x.val - 43) := by
    decide +kernel
  exact (hb ⟨n,by omega⟩ hl).not_ge (six_linear hl hm)

theorem order91 (hm : m ∈ thresholds 6 91) : 1526 ≤ m := by
  have h := six_balanced (by decide : 53 ≤ 91) hm
  omega

theorem six_cutoff {N : ℕ} (h : ∀ n, N ≤ n → eventualSix n ∈ thresholds 6 n) :
    92 ≤ N := by
  by_contra! hN
  exact six_failure (by decide : 43 ≤ 91) le_rfl (h 91 (by omega))

#print axioms six_balanced
#print axioms six_cutoff
end Bounds1011
