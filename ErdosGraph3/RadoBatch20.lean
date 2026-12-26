import ErdosGraph3.RadoBatch16

/-!
# Verification through independence bound 20
-/

namespace Bounds112.Finite

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem checked17 : Earlier data 17 :=
  Earlier.next checked16 (by decide +kernel)

theorem checked18 : Earlier data 18 :=
  Earlier.next checked17 (by decide +kernel)

theorem checked19 : Earlier data 19 :=
  Earlier.next checked18 (by decide +kernel)

theorem checked20 : Earlier data 20 :=
  Earlier.next checked19 (by decide +kernel)

#print axioms checked20
end Bounds112.Finite
