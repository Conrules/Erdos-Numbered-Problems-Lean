import ErdosGraph3.TriangleWide
import ErdosGraph3.TriangleDense
import ErdosGraph3.TriangleCutoff
import ErdosGraph3.TriangleSeven

/-!
# Two 40-vertex witnesses for Erdős 1011

Distinct graph parameters favour different orders after extension.
The first graph has 215 edges, while the second has an independent
set of size 14. Their Mycielskians have 685 and 679 edges. In
particular we obtain lower bounds for seven colours from order 81
and for eight colours from order 163.

For comparison the bound of OpenAI Codex and Cinna Davis starts
at order 87 and becomes floor((n-23)²/4) - 191 for the maximum
edge count at order 108. We keep the extra 1 for the forcing
threshold throughout.
https://itsdavis.com/solved-conjectures/results/erdos-1011/
-/

namespace Bounds1011

variable {n m : ℕ}

theorem six_40_linear (hn : 40 ≤ n) (hm : m ∈ thresholds 6 n) :
    216 + 13*(n-40) ≤ m := by
  have h := Dense.seed.linear hn hm
  omega

theorem six_40_dense (hn : 41 ≤ n) (hm : m ∈ thresholds 6 n) :
    (n-16)^2/4 + 73 ≤ m := by
  have h := Dense.seed.balanced (s := 16) rfl (by omega) (by omega) hm
  omega

theorem six_40_wide (hn : 42 ≤ n) (hm : m ∈ thresholds 6 n) :
    (n-15)^2/4 + 60 ≤ m := by
  have h := Wide.seed.balanced (s := 15) rfl (by omega) (by omega) hm
  omega

theorem six_failure_40_107 (hl : 40 ≤ n) (hu : n ≤ 107) :
    eventualSix n ∉ thresholds 6 n := by
  by_cases h : 43 ≤ n
  · exact six_failure_to107 h hu
  intro hm
  have lo := six_40_linear hl hm
  have t : n = 40 ∨ n = 41 ∨ n = 42 := by omega
  unfold eventualSix at lo
  rcases t with rfl|rfl|rfl <;> omega

theorem seed81_dense : Seed 6 81 685 40 14 := Dense.seed.lift
theorem seed81_wide : Seed 6 81 679 40 15 := Wide.seed.lift

theorem seven_81_linear (hn : 81 ≤ n) (hm : m ∈ thresholds 7 n) :
    686 + 40*(n-81) ≤ m := by
  have h := seed81_dense.linear hn hm
  omega

theorem seven_81_dense (hn : 106 ≤ n) (hm : m ∈ thresholds 7 n) :
    (n-27)^2/4 + 126 ≤ m := by
  have h := seed81_dense.balanced (s := 27) rfl (by omega) (by omega) hm
  omega

theorem seven_81_wide (hn : 105 ≤ n) (hm : m ∈ thresholds 7 n) :
    (n-26)^2/4 + 80 ≤ m := by
  have h := seed81_wide.balanced (s := 26) rfl (by omega) (by omega) hm
  omega

/-- Comparison in the overlapping range with the seven-colour construction. -/
def previousSeven (n : ℕ) : ℕ :=
  if n < 108 then 713 + 43*(n-87) else (n-23)^2/4 - 190

theorem seven_gain (hl : 87 ≤ n) (hu : n ≤ 204) (hm : m ∈ thresholds 7 n) :
    previousSeven n < m := by
  by_cases h : 108 ≤ n
  · have hb : ∀ x : Fin 205, 108 ≤ x.val →
        previousSeven x.val < (x.val-26)^2/4 + 80 := by decide +kernel
    exact (hb ⟨n,by omega⟩ h).trans_le (seven_81_wide (show 105 ≤ n by omega) hm)
  rw [previousSeven, if_pos (by omega)]
  have h' := seven_81_linear (by omega) hm
  omega

theorem seed163 : Seed 7 163 2136 81 41 := seed81_dense.lift

theorem eight_163_linear (hn : 163 ≤ n) (hm : m ∈ thresholds 8 n) :
    2137 + 81*(n-163) ≤ m := by
  have := seed163.linear hn hm
  omega

theorem eight_163_balanced (hn : 202 ≤ n) (hm : m ∈ thresholds 8 n) :
    (n-41)^2/4 ≤ m + 1184 := by
  have := seed163.balanced (s := 41) rfl (by omega) (by omega) hm
  omega

#print axioms six_failure_40_107
#print axioms seven_gain
#print axioms eight_163_balanced
end Bounds1011
