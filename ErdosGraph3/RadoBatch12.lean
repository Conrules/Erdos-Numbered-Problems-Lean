import ErdosGraph3.RadoBatch8

/-!
# Verification through independence bound 12
-/

namespace Bounds112.Finite

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem checked9 : Earlier data 9 :=
  Earlier.next checked8 (by decide +kernel)

theorem checked10 : Earlier data 10 :=
  Earlier.next checked9 (by decide +kernel)

theorem checked11 : Earlier data 11 :=
  Earlier.next checked10 (by decide +kernel)

theorem checked12 : Earlier data 12 :=
  Earlier.next checked11 (by decide +kernel)

#print axioms checked12
end Bounds112.Finite
