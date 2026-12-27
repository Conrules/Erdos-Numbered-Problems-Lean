import ErdosGraph3.BoxBaseline

/-!
# Numerical comparisons with ordinary expansion

The figures on the left are verified lower bounds on
the costs of the original splitting rule.
-/

namespace Bounds609.Box
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem baseline3000 : 2059352717668682 ≤ Z 3000 1 := by
  exact le_trans (by decide +kernel) (Baseline.estimate_le
    (by decide : 0 < 1500) (by decide : 1500 ≤ 3000))

theorem baseline8192 : 27859502236825957466 ≤ Z 8192 1 := by
  exact le_trans (by decide +kernel) (Baseline.estimate_le
    (by decide : 0 < 4096) (by decide : 4096 ≤ 8192))

theorem previous8192 {k : ℕ} (hk : Earlier 8192 1 k) :
    13929751118412978733 ≤ k := by
  have := baseline8192.trans hk.half
  omega

#print axioms baseline3000
#print axioms baseline8192
#print axioms previous8192
end Bounds609.Box
