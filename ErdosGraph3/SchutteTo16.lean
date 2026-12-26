import ErdosGraph3.SchutteTable

/-!
# Finite lower bounds for problem 902, n = 4 to 16

Each table is an input to Scheme.lower. The kernel checks the covering
recursion and the integer inequalities, including all intermediate levels.
No optimality claim is made.
-/

namespace Bounds902
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem f4_lower : 50 ≤ f 4 := by
  exact Scheme.lower (n := 4) (N := 49) (xs :=
    [51, 25, 12, 5, 1]) (by decide +kernel)
#print axioms f4_lower

theorem f5_lower : 122 ≤ f 5 := by
  exact Scheme.lower (n := 5) (N := 121) (xs :=
    [123, 61, 30, 14, 6, 1]) (by decide +kernel)
#print axioms f5_lower

theorem f6_lower : 282 ≤ f 6 := by
  exact Scheme.lower (n := 6) (N := 281) (xs :=
    [283, 141, 70, 34, 16, 7, 1]) (by decide +kernel)
#print axioms f6_lower

theorem f7_lower : 666 ≤ f 7 := by
  exact Scheme.lower (n := 7) (N := 665) (xs :=
    [667, 333, 166, 82, 40, 19, 8, 1]) (by decide +kernel)
#print axioms f7_lower

theorem f8_lower : 1498 ≤ f 8 := by
  exact Scheme.lower (n := 8) (N := 1497) (xs :=
    [1499, 749, 374, 186, 92, 45, 21, 9, 1]) (by decide +kernel)
#print axioms f8_lower

theorem f9_lower : 3418 ≤ f 9 := by
  exact Scheme.lower (n := 9) (N := 3417) (xs :=
    [3419, 1709, 854, 426, 212, 105, 51, 24, 10, 1]) (by decide +kernel)
#print axioms f9_lower

theorem f10_lower : 7505 ≤ f 10 := by
  exact Scheme.lower (n := 10) (N := 7504) (xs :=
    [7511, 3755, 1877, 938, 468, 233, 115, 56, 26, 11, 1]) (by decide +kernel)
#print axioms f10_lower

theorem f11_lower : 16617 ≤ f 11 := by
  exact Scheme.lower (n := 11) (N := 16616) (xs :=
    [16639, 8319, 4159, 2079, 1039, 519, 259, 128, 62, 29, 12, 1]) (by decide +kernel)
#print axioms f11_lower

theorem f12_lower : 35984 ≤ f 12 := by
  exact Scheme.lower (n := 12) (N := 35983) (xs :=
    [36031, 18015, 9007, 4503, 2251, 1125, 562, 280, 138, 67, 31, 13, 1]) (by decide +kernel)
#print axioms f12_lower

theorem f13_lower : 78594 ≤ f 13 := by
  exact Scheme.lower (n := 13) (N := 78593) (xs :=
    [78623, 39311, 19655, 9827, 4913, 2456, 1227, 612, 304, 150, 73, 34, 14, 1]) (by decide +kernel)
#print axioms f13_lower

theorem f14_lower : 171252 ≤ f 14 := by
  exact Scheme.lower (n := 14) (N := 171251) (xs :=
    [171519, 85759, 42879, 21439, 10719, 5359, 2679, 1339, 669, 334, 165, 80, 37, 15, 1]) (by decide +kernel)
#print axioms f14_lower

theorem f15_lower : 363273 ≤ f 15 := by
  exact Scheme.lower (n := 15) (N := 363272) (xs :=
    [363295, 181647, 90823, 45411, 22705, 11352, 5675, 2836, 1416, 706, 351, 173, 84, 39, 16, 
      1]) (by decide +kernel)
#print axioms f15_lower

theorem f16_lower : 789257 ≤ f 16 := by
  exact Scheme.lower (n := 16) (N := 789256) (xs :=
    [789279, 394639, 197319, 98659, 49329, 24664, 12331, 6164, 3080, 1538, 767, 381, 188, 91, 
      42, 17, 1]) (by decide +kernel)
#print axioms f16_lower

end Bounds902
