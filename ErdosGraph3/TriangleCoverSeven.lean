import ErdosGraph3.ParityCoverExamples
import ErdosGraph3.TriangleThreshold77

/-!
# Seven-colour triangle thresholds from order 71

At order 84 we have 710 edges and disjoint independent sets of
sizes 37 and 24. Enlarging and balancing them yields the additive
correction −178 for the edge maximum as a lower bound. This
improves on the construction of OpenAI Codex and Cinna Davis,
which gives −191 beginning at order 108. The exact correction
is not determined by this argument.
https://itsdavis.com/solved-conjectures/results/erdos-1011/

The forcing threshold is one larger than the edge maximum.
-/

namespace Bounds1011
open Bounds1013.Parity
variable {n m : ℕ}

theorem seven_71_linear (hn : 71 ≤ n) (hm : m ∈ thresholds 7 n) :
    605 + 24*(n-71) ≤ m := by
  have := U71.seed.linear hn hm
  omega

theorem seven_71_balanced (hn : 77 ≤ n) (hm : m ∈ thresholds 7 n) :
    (n-30)^2/4 + 197 ≤ m := by
  have := U71.seed.balanced (s := 30) rfl (by omega) (by omega) hm
  omega

theorem seven_84_linear (hn : 84 ≤ n) (hm : m ∈ thresholds 7 n) :
    711 + 37*(n-84) ≤ m := by
  have := U84.seed.linear hn hm
  omega

theorem seven_84_balanced (hn : 96 ≤ n) (hm : m ∈ thresholds 7 n) :
    (n-23)^2/4 ≤ m + 177 := by
  have := U84.seed.balanced (s := 23) rfl (by omega) (by omega) hm
  omega

theorem seven_84_gap (hn : 87 ≤ n) (hm : m ∈ thresholds 7 n) :
    previousSeven n + 13 ≤ m := by
  unfold previousSeven
  by_cases h : 108 ≤ n
  · have := seven_84_balanced (by omega) hm
    rw [if_neg (by omega)]
    have ho : 190 ≤ (n-23)^2/4 := by
      have hp := Nat.pow_le_pow_left (show 85 ≤ n-23 by omega) 2
      omega
    omega
  rw [if_pos (by omega)]
  by_cases ha : 96 ≤ n
  · have := seven_84_balanced ha hm
    have hq : ∀ i : Fin 108, 96 ≤ i.val →
        713 + 43*(i.val-87) + 13 + 177 ≤ (i.val-23)^2/4 := by decide +kernel
    have hp := hq ⟨n,by omega⟩ ha
    dsimp at hp
    omega
  have := seven_84_linear (by omega) hm
  omega

theorem seven_correction_178 {C : ℤ} {N : ℕ}
    (h : ∀ n, N ≤ n → ∃ m ∈ thresholds 7 n, (m : ℤ) = (((n-23)^2/4 : ℕ) : ℤ) + C + 1) :
    -178 ≤ C := by
  obtain ⟨m,hm,he⟩ := h (max 96 N) (le_max_right _ _)
  have := seven_84_balanced (le_max_left _ _) hm
  omega

theorem seed143 : Seed 7 143 1883 71 25 := U71.seed.lift

theorem eight_143_linear (hn : 143 ≤ n) (hm : m ∈ thresholds 8 n) :
    1884 + 71*(n-143) ≤ m := by
  have := seed143.linear hn hm
  omega

theorem eight_143_balanced (hn : 188 ≤ n) (hm : m ∈ thresholds 8 n) :
    (n-47)^2/4 + 109 ≤ m := by
  have := seed143.balanced (s := 47) rfl (by omega) (by omega) hm
  omega

#print axioms seven_71_linear
#print axioms seven_71_balanced
#print axioms seven_84_balanced
#print axioms seven_84_gap
#print axioms seven_correction_178
#print axioms eight_143_balanced
end Bounds1011
