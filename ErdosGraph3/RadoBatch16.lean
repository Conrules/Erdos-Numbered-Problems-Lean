import ErdosGraph3.RadoBatch12

/-!
# Verification through independence bound 16
-/

namespace Bounds112.Finite

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem checked13 : Earlier data 13 :=
  Earlier.next checked12 (by decide +kernel)

theorem checked14 : Earlier data 14 :=
  Earlier.next checked13 (by decide +kernel)

theorem checked15 : Earlier data 15 :=
  Earlier.next checked14 (by decide +kernel)

theorem checked16 : Earlier data 16 :=
  Earlier.next checked15 (by decide +kernel)

#print axioms checked16
end Bounds112.Finite
