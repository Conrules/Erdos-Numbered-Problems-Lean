import ErdosGraph3.RadoBatch20

/-!
# Verification through independence bound 23
-/

namespace Bounds112.Finite

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem checked21 : Earlier data 21 :=
  Earlier.next checked20 (by decide +kernel)

theorem checked22 : Earlier data 22 :=
  Earlier.next checked21 (by decide +kernel)

theorem checked23 : Earlier data 23 :=
  Earlier.next checked22 (by decide +kernel)

#print axioms checked23
end Bounds112.Finite
