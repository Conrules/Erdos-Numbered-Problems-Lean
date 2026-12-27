import ErdosGraph3.FiveWheel11Table
import ErdosGraph3.FiveFixedHost
import ErdosGraph3.FiveElevenSplit

/-!
# Wheel11 local equalities and zero marginal sums

Each declaration checks all continuations of its prefix using only
kernel reduction. The final theorem combines the entire list.
-/

namespace Bounds811.Five.Wheel11
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem margins : Atlas.beginning data.margins = true := by decide +kernel

private theorem p00000 : data.fixedPart .wheel 0 0 0 0 0 = true := by decide +kernel
private theorem p00001 : data.fixedPart .wheel 0 0 0 0 1 = true := by decide +kernel
private theorem p00010 : data.fixedPart .wheel 0 0 0 1 0 = true := by decide +kernel
private theorem p00011 : data.fixedPart .wheel 0 0 0 1 1 = true := by decide +kernel
private theorem p00012 : data.fixedPart .wheel 0 0 0 1 2 = true := by decide +kernel
private theorem p00100 : data.fixedPart .wheel 0 0 1 0 0 = true := by decide +kernel
private theorem p00101 : data.fixedPart .wheel 0 0 1 0 1 = true := by decide +kernel
private theorem p00102 : data.fixedPart .wheel 0 0 1 0 2 = true := by decide +kernel
private theorem p00110 : data.fixedPart .wheel 0 0 1 1 0 = true := by decide +kernel
private theorem p00111 : data.fixedPart .wheel 0 0 1 1 1 = true := by decide +kernel
private theorem p00112 : data.fixedPart .wheel 0 0 1 1 2 = true := by decide +kernel
private theorem p00120 : data.fixedPart .wheel 0 0 1 2 0 = true := by decide +kernel
private theorem p00121 : data.fixedPart .wheel 0 0 1 2 1 = true := by decide +kernel
private theorem p00122 : data.fixedPart .wheel 0 0 1 2 2 = true := by decide +kernel
private theorem p00123 : data.fixedPart .wheel 0 0 1 2 3 = true := by decide +kernel
private theorem p01000 : data.fixedPart .wheel 0 1 0 0 0 = true := by decide +kernel
private theorem p01001 : data.fixedPart .wheel 0 1 0 0 1 = true := by decide +kernel
private theorem p01002 : data.fixedPart .wheel 0 1 0 0 2 = true := by decide +kernel
private theorem p01010 : data.fixedPart .wheel 0 1 0 1 0 = true := by decide +kernel
private theorem p01011 : data.fixedPart .wheel 0 1 0 1 1 = true := by decide +kernel
private theorem p01012 : data.fixedPart .wheel 0 1 0 1 2 = true := by decide +kernel
private theorem p01020 : data.fixedPart .wheel 0 1 0 2 0 = true := by decide +kernel
private theorem p01021 : data.fixedPart .wheel 0 1 0 2 1 = true := by decide +kernel
private theorem p01022 : data.fixedPart .wheel 0 1 0 2 2 = true := by decide +kernel
private theorem p01023 : data.fixedPart .wheel 0 1 0 2 3 = true := by decide +kernel
private theorem p01100 : data.fixedPart .wheel 0 1 1 0 0 = true := by decide +kernel
private theorem p01101 : data.fixedPart .wheel 0 1 1 0 1 = true := by decide +kernel
private theorem p01102 : data.fixedPart .wheel 0 1 1 0 2 = true := by decide +kernel
private theorem p01110 : data.fixedPart .wheel 0 1 1 1 0 = true := by decide +kernel
private theorem p01111 : data.fixedPart .wheel 0 1 1 1 1 = true := by decide +kernel
private theorem p01112 : data.fixedPart .wheel 0 1 1 1 2 = true := by decide +kernel
private theorem p01120 : data.fixedPart .wheel 0 1 1 2 0 = true := by decide +kernel
private theorem p01121 : data.fixedPart .wheel 0 1 1 2 1 = true := by decide +kernel
private theorem p01122 : data.fixedPart .wheel 0 1 1 2 2 = true := by decide +kernel
private theorem p01123 : data.fixedPart .wheel 0 1 1 2 3 = true := by decide +kernel
private theorem p01200 : data.fixedPart .wheel 0 1 2 0 0 = true := by decide +kernel
private theorem p01201 : data.fixedPart .wheel 0 1 2 0 1 = true := by decide +kernel
private theorem p01202 : data.fixedPart .wheel 0 1 2 0 2 = true := by decide +kernel
private theorem p01203 : data.fixedPart .wheel 0 1 2 0 3 = true := by decide +kernel
private theorem p01210 : data.fixedPart .wheel 0 1 2 1 0 = true := by decide +kernel
private theorem p01211 : data.fixedPart .wheel 0 1 2 1 1 = true := by decide +kernel
private theorem p01212 : data.fixedPart .wheel 0 1 2 1 2 = true := by decide +kernel
private theorem p01213 : data.fixedPart .wheel 0 1 2 1 3 = true := by decide +kernel
private theorem p01220 : data.fixedPart .wheel 0 1 2 2 0 = true := by decide +kernel
private theorem p01221 : data.fixedPart .wheel 0 1 2 2 1 = true := by decide +kernel
private theorem p01222 : data.fixedPart .wheel 0 1 2 2 2 = true := by decide +kernel
private theorem p01223 : data.fixedPart .wheel 0 1 2 2 3 = true := by decide +kernel
private theorem p01230 : data.fixedPart .wheel 0 1 2 3 0 = true := by decide +kernel
private theorem p01231 : data.fixedPart .wheel 0 1 2 3 1 = true := by decide +kernel
private theorem p01232 : data.fixedPart .wheel 0 1 2 3 2 = true := by decide +kernel
private theorem p01233 : data.fixedPart .wheel 0 1 2 3 3 = true := by decide +kernel
private theorem p01234 : data.fixedPart .wheel 0 1 2 3 4 = true := by decide +kernel

theorem entries : Atlas.batch5 (data.fixedPart .wheel) = true :=
  Eleven.cover5 (data.fixedPart .wheel)
    p00000 p00001 p00010 p00011 p00012 p00100 p00101 p00102
    p00110 p00111 p00112 p00120 p00121 p00122 p00123 p01000
    p01001 p01002 p01010 p01011 p01012 p01020 p01021 p01022
    p01023 p01100 p01101 p01102 p01110 p01111 p01112 p01120
    p01121 p01122 p01123 p01200 p01201 p01202 p01203 p01210
    p01211 p01212 p01213 p01220 p01221 p01222 p01223 p01230
    p01231 p01232 p01233 p01234

#print axioms entries
end Bounds811.Five.Wheel11
