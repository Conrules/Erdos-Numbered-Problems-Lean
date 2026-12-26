import ErdosGraph3.TriangleFortyFour
import ErdosGraph3.TriangleSix

/-!
# The six-colour cutoff in Erdős problem 1011 is at least 108

The graph from TriangleFortyFour has 232 edges. Its independent
sets have sizes 20 and 11 and leave just 13 vertices. Enlarging
the two sets preserves the excess 232 - 20*11 = 12.

Thus M₆(n) ≥ floor((n-13)²/4) + 12 for every n ≥ 52. Relative
to the eventual formula from Davis and contributors, the gain
in the forcing threshold is at least 54 - floor(n/2).
https://itsdavis.com/solved-conjectures/results/erdos-1011/
-/

namespace Bounds1011

variable {n m : ℕ}

theorem six_thirteen (hn : 52 ≤ n) (hm : m ∈ thresholds 6 n) :
    (n-13)^2/4 + 13 ≤ m := by
  have h := FortyFour.seed.balanced (s := 13) rfl (by omega) (by omega) hm
  omega

theorem six_thirteen_gap (hn : 52 ≤ n) (hm : m ∈ thresholds 6 n) :
    eventualSix n + 54 ≤ m + n/2 := by
  have h := six_thirteen hn hm
  obtain ⟨j,hj|hj⟩ : ∃ j, n = 13 + 2*j ∨ n = 13 + (2*j+1) :=
    ⟨(n-13)/2,by omega⟩
  · unfold eventualSix
    have hv := Nat.mul_le_mul_right j (show 19 ≤ j by omega)
    rw [hj,Nat.add_sub_cancel_left] at h
    rw [hj]
    ring_nf at hv h ⊢
    omega
  · unfold eventualSix
    have hv := Nat.mul_le_mul_right j (show 19 ≤ j by omega)
    rw [hj,Nat.add_sub_cancel_left] at h
    rw [hj]
    ring_nf at hv h ⊢
    omega

theorem order107 (hm : m ∈ thresholds 6 107) : 2222 ≤ m := by
  have h := six_thirteen (by decide : 52 ≤ 107) hm
  omega

theorem six_failure_to107 (hl : 43 ≤ n) (hu : n ≤ 107) : eventualSix n ∉ thresholds 6 n := by
  by_cases hn : 52 ≤ n
  · intro hm
    have := six_thirteen_gap hn hm
    omega
  exact six_failure hl (by omega)

/-- Any start of validity for the stated eventual formula is at least 108. -/
theorem six_cutoff_108 {N : ℕ} (h : ∀ n, N ≤ n → eventualSix n ∈ thresholds 6 n) :
    108 ≤ N := by
  by_contra! hN
  exact six_failure_to107 (by decide : 43 ≤ 107) le_rfl (h 107 (by omega))

theorem six_least_cutoff {N : ℕ}
    (h : ∀ n, N ≤ n → IsLeast (thresholds 6 n) (eventualSix n)) : 108 ≤ N :=
  six_cutoff_108 fun n hn => (h n hn).1

#print axioms six_thirteen_gap
#print axioms six_least_cutoff
end Bounds1011
