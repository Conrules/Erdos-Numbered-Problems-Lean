import ErdosGraph3.RadoData

/-!
# Verification through independence bound 8
-/

namespace Bounds112.Finite

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem checked1 : Earlier data 1 :=
  Earlier.next (Earlier.start data) (by decide +kernel)

theorem checked2 : Earlier data 2 :=
  Earlier.next checked1 (by decide +kernel)

theorem checked3 : Earlier data 3 :=
  Earlier.next checked2 (by decide +kernel)

theorem checked4 : Earlier data 4 :=
  Earlier.next checked3 (by decide +kernel)

theorem checked5 : Earlier data 5 :=
  Earlier.next checked4 (by decide +kernel)

theorem checked6 : Earlier data 6 :=
  Earlier.next checked5 (by decide +kernel)

theorem checked7 : Earlier data 7 :=
  Earlier.next checked6 (by decide +kernel)

theorem checked8 : Earlier data 8 :=
  Earlier.next checked7 (by decide +kernel)

#print axioms checked8
end Bounds112.Finite
