import ErdosGraph3.FiveAlmost14Table
import ErdosGraph3.FiveHostTest
import ErdosGraph3.FiveTenSplit

/-!
# Almost14 local equalities and unused labels

Each declaration checks all continuations of its prefix using only
kernel reduction. The final theorem combines the entire list.
-/

namespace Bounds811.Five.Almost14
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem fresh : Atlas.beginning (data.freshTest 14) = true := by decide +kernel

theorem zero : Pack.dot (data.rows 0) (data.rows 0) = 0 := by decide +kernel

private theorem p00000 : data.hostPart .almost 0 0 0 0 0 = true := by decide +kernel
private theorem p00001 : data.hostPart .almost 0 0 0 0 1 = true := by decide +kernel
private theorem p00010 : data.hostPart .almost 0 0 0 1 0 = true := by decide +kernel
private theorem p00011 : data.hostPart .almost 0 0 0 1 1 = true := by decide +kernel
private theorem p00012 : data.hostPart .almost 0 0 0 1 2 = true := by decide +kernel
private theorem p00100 : data.hostPart .almost 0 0 1 0 0 = true := by decide +kernel
private theorem p00101 : data.hostPart .almost 0 0 1 0 1 = true := by decide +kernel
private theorem p00102 : data.hostPart .almost 0 0 1 0 2 = true := by decide +kernel
private theorem p00110 : data.hostPart .almost 0 0 1 1 0 = true := by decide +kernel
private theorem p00111 : data.hostPart .almost 0 0 1 1 1 = true := by decide +kernel
private theorem p00112 : data.hostPart .almost 0 0 1 1 2 = true := by decide +kernel
private theorem p00120 : data.hostPart .almost 0 0 1 2 0 = true := by decide +kernel
private theorem p00121 : data.hostPart .almost 0 0 1 2 1 = true := by decide +kernel
private theorem p00122 : data.hostPart .almost 0 0 1 2 2 = true := by decide +kernel
private theorem p00123 : data.hostPart .almost 0 0 1 2 3 = true := by decide +kernel
private theorem p01000 : data.hostPart .almost 0 1 0 0 0 = true := by decide +kernel
private theorem p01001 : data.hostPart .almost 0 1 0 0 1 = true := by decide +kernel
private theorem p01002 : data.hostPart .almost 0 1 0 0 2 = true := by decide +kernel
private theorem p01010 : data.hostPart .almost 0 1 0 1 0 = true := by decide +kernel
private theorem p01011 : data.hostPart .almost 0 1 0 1 1 = true := by decide +kernel
private theorem p01012 : data.hostPart .almost 0 1 0 1 2 = true := by decide +kernel
private theorem p01020 : data.hostPart .almost 0 1 0 2 0 = true := by decide +kernel
private theorem p01021 : data.hostPart .almost 0 1 0 2 1 = true := by decide +kernel
private theorem p01022 : data.hostPart .almost 0 1 0 2 2 = true := by decide +kernel
private theorem p01023 : data.hostPart .almost 0 1 0 2 3 = true := by decide +kernel
private theorem p01100 : data.hostPart .almost 0 1 1 0 0 = true := by decide +kernel
private theorem p01101 : data.hostPart .almost 0 1 1 0 1 = true := by decide +kernel
private theorem p01102 : data.hostPart .almost 0 1 1 0 2 = true := by decide +kernel
private theorem p01110 : data.hostPart .almost 0 1 1 1 0 = true := by decide +kernel
private theorem p01111 : data.hostPart .almost 0 1 1 1 1 = true := by decide +kernel
private theorem p01112 : data.hostPart .almost 0 1 1 1 2 = true := by decide +kernel
private theorem p01120 : data.hostPart .almost 0 1 1 2 0 = true := by decide +kernel
private theorem p01121 : data.hostPart .almost 0 1 1 2 1 = true := by decide +kernel
private theorem p01122 : data.hostPart .almost 0 1 1 2 2 = true := by decide +kernel
private theorem p01123 : data.hostPart .almost 0 1 1 2 3 = true := by decide +kernel
private theorem p01200 : data.hostPart .almost 0 1 2 0 0 = true := by decide +kernel
private theorem p01201 : data.hostPart .almost 0 1 2 0 1 = true := by decide +kernel
private theorem p01202 : data.hostPart .almost 0 1 2 0 2 = true := by decide +kernel
private theorem p01203 : data.hostPart .almost 0 1 2 0 3 = true := by decide +kernel
private theorem p01210 : data.hostPart .almost 0 1 2 1 0 = true := by decide +kernel
private theorem p01211 : data.hostPart .almost 0 1 2 1 1 = true := by decide +kernel
private theorem p01212 : data.hostPart .almost 0 1 2 1 2 = true := by decide +kernel
private theorem p01213 : data.hostPart .almost 0 1 2 1 3 = true := by decide +kernel
private theorem p01220 : data.hostPart .almost 0 1 2 2 0 = true := by decide +kernel
private theorem p01221 : data.hostPart .almost 0 1 2 2 1 = true := by decide +kernel
private theorem p01222 : data.hostPart .almost 0 1 2 2 2 = true := by decide +kernel
private theorem p01223 : data.hostPart .almost 0 1 2 2 3 = true := by decide +kernel
private theorem p01230 : data.hostPart .almost 0 1 2 3 0 = true := by decide +kernel
private theorem p01231 : data.hostPart .almost 0 1 2 3 1 = true := by decide +kernel
private theorem p01232 : data.hostPart .almost 0 1 2 3 2 = true := by decide +kernel
private theorem p01233 : data.hostPart .almost 0 1 2 3 3 = true := by decide +kernel
private theorem p01234 : data.hostPart .almost 0 1 2 3 4 = true := by decide +kernel

theorem entries : Atlas.batch5 (data.hostPart .almost) = true :=
  Ten.cover5 (data.hostPart .almost)
    p00000 p00001 p00010 p00011 p00012 p00100 p00101 p00102
    p00110 p00111 p00112 p00120 p00121 p00122 p00123 p01000
    p01001 p01002 p01010 p01011 p01012 p01020 p01021 p01022
    p01023 p01100 p01101 p01102 p01110 p01111 p01112 p01120
    p01121 p01122 p01123 p01200 p01201 p01202 p01203 p01210
    p01211 p01212 p01213 p01220 p01221 p01222 p01223 p01230
    p01231 p01232 p01233 p01234

#print axioms entries
end Bounds811.Five.Almost14
