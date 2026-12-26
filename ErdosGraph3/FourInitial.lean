import ErdosGraph3.FourNormalize
import ErdosGraph3.FourDot

/-! # The Gram tests after relabelling -/

namespace Bounds811.Four

def Initial (F : C → Col → Col → ℤ) (s : ℤ) : Prop :=
  ∀ (b : Fin 2) (c : Fin 3) (d : Fin 4) (e : Fin 5),
    test F s (up (by decide) b) (up (by decide) c)
      (up (by decide) d) (up (by decide) e) = true

set_option maxHeartbeats 4000000 in
theorem even_init : Initial evenPart 144 := by
  unfold Initial
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem odd_init : Initial oddPart 20 := by
  unfold Initial
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem spoke_init : Initial spoke 20 := by
  unfold Initial
  decide +kernel

end Bounds811.Four
