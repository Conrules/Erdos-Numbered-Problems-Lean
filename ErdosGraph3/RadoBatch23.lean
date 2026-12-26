import ErdosGraph3.RadoBatch20

/-!
# Verification through independence bound 23
-/

namespace Bounds112.Finite

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

private theorem part21_20 : allLess 20 (one data 20) = true :=
  by decide +kernel

private theorem part21_40 : allLess 40 (one data 20) = true :=
  append_tests (m := 20) (n := 20) part21_20 (by decide +kernel)

private theorem part21_60 : allLess 60 (one data 20) = true :=
  append_tests (m := 40) (n := 20) part21_40 (by decide +kernel)

private theorem part21_80 : allLess 80 (one data 20) = true :=
  append_tests (m := 60) (n := 20) part21_60 (by decide +kernel)

private theorem part21_100 : allLess 100 (one data 20) = true :=
  append_tests (m := 80) (n := 20) part21_80 (by decide +kernel)

private theorem part21_120 : allLess 120 (one data 20) = true :=
  append_tests (m := 100) (n := 20) part21_100 (by decide +kernel)

private theorem part21_140 : allLess 140 (one data 20) = true :=
  append_tests (m := 120) (n := 20) part21_120 (by decide +kernel)

private theorem part21_160 : allLess 160 (one data 20) = true :=
  append_tests (m := 140) (n := 20) part21_140 (by decide +kernel)

private theorem part21_180 : allLess 180 (one data 20) = true :=
  append_tests (m := 160) (n := 20) part21_160 (by decide +kernel)

private theorem part21_200 : allLess 200 (one data 20) = true :=
  append_tests (m := 180) (n := 20) part21_180 (by decide +kernel)

private theorem part21_220 : allLess 220 (one data 20) = true :=
  append_tests (m := 200) (n := 20) part21_200 (by decide +kernel)

private theorem part21_240 : allLess 240 (one data 20) = true :=
  append_tests (m := 220) (n := 20) part21_220 (by decide +kernel)

private theorem part21_260 : allLess 260 (one data 20) = true :=
  append_tests (m := 240) (n := 20) part21_240 (by decide +kernel)

private theorem part21_280 : allLess 280 (one data 20) = true :=
  append_tests (m := 260) (n := 20) part21_260 (by decide +kernel)

private theorem part21_300 : allLess 300 (one data 20) = true :=
  append_tests (m := 280) (n := 20) part21_280 (by decide +kernel)

private theorem part21_320 : allLess 320 (one data 20) = true :=
  append_tests (m := 300) (n := 20) part21_300 (by decide +kernel)

private theorem part21_340 : allLess 340 (one data 20) = true :=
  append_tests (m := 320) (n := 20) part21_320 (by decide +kernel)

private theorem part21_360 : allLess 360 (one data 20) = true :=
  append_tests (m := 340) (n := 20) part21_340 (by decide +kernel)

private theorem part21_380 : allLess 380 (one data 20) = true :=
  append_tests (m := 360) (n := 20) part21_360 (by decide +kernel)

private theorem part21_385 : allLess 385 (one data 20) = true :=
  append_tests (m := 380) (n := 5) part21_380 (by decide +kernel)

theorem checked21 : Earlier data 21 := by
  apply Earlier.next checked20
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part21_385⟩

private theorem part22_20 : allLess 20 (one data 21) = true :=
  by decide +kernel

private theorem part22_40 : allLess 40 (one data 21) = true :=
  append_tests (m := 20) (n := 20) part22_20 (by decide +kernel)

private theorem part22_60 : allLess 60 (one data 21) = true :=
  append_tests (m := 40) (n := 20) part22_40 (by decide +kernel)

private theorem part22_80 : allLess 80 (one data 21) = true :=
  append_tests (m := 60) (n := 20) part22_60 (by decide +kernel)

private theorem part22_100 : allLess 100 (one data 21) = true :=
  append_tests (m := 80) (n := 20) part22_80 (by decide +kernel)

private theorem part22_120 : allLess 120 (one data 21) = true :=
  append_tests (m := 100) (n := 20) part22_100 (by decide +kernel)

private theorem part22_140 : allLess 140 (one data 21) = true :=
  append_tests (m := 120) (n := 20) part22_120 (by decide +kernel)

private theorem part22_160 : allLess 160 (one data 21) = true :=
  append_tests (m := 140) (n := 20) part22_140 (by decide +kernel)

private theorem part22_180 : allLess 180 (one data 21) = true :=
  append_tests (m := 160) (n := 20) part22_160 (by decide +kernel)

private theorem part22_200 : allLess 200 (one data 21) = true :=
  append_tests (m := 180) (n := 20) part22_180 (by decide +kernel)

private theorem part22_220 : allLess 220 (one data 21) = true :=
  append_tests (m := 200) (n := 20) part22_200 (by decide +kernel)

private theorem part22_240 : allLess 240 (one data 21) = true :=
  append_tests (m := 220) (n := 20) part22_220 (by decide +kernel)

private theorem part22_260 : allLess 260 (one data 21) = true :=
  append_tests (m := 240) (n := 20) part22_240 (by decide +kernel)

private theorem part22_280 : allLess 280 (one data 21) = true :=
  append_tests (m := 260) (n := 20) part22_260 (by decide +kernel)

private theorem part22_300 : allLess 300 (one data 21) = true :=
  append_tests (m := 280) (n := 20) part22_280 (by decide +kernel)

private theorem part22_320 : allLess 320 (one data 21) = true :=
  append_tests (m := 300) (n := 20) part22_300 (by decide +kernel)

private theorem part22_340 : allLess 340 (one data 21) = true :=
  append_tests (m := 320) (n := 20) part22_320 (by decide +kernel)

private theorem part22_360 : allLess 360 (one data 21) = true :=
  append_tests (m := 340) (n := 20) part22_340 (by decide +kernel)

private theorem part22_380 : allLess 380 (one data 21) = true :=
  append_tests (m := 360) (n := 20) part22_360 (by decide +kernel)

private theorem part22_400 : allLess 400 (one data 21) = true :=
  append_tests (m := 380) (n := 20) part22_380 (by decide +kernel)

private theorem part22_419 : allLess 419 (one data 21) = true :=
  append_tests (m := 400) (n := 19) part22_400 (by decide +kernel)

theorem checked22 : Earlier data 22 := by
  apply Earlier.next checked21
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part22_419⟩

private theorem part23_20 : allLess 20 (one data 22) = true :=
  by decide +kernel

private theorem part23_40 : allLess 40 (one data 22) = true :=
  append_tests (m := 20) (n := 20) part23_20 (by decide +kernel)

private theorem part23_60 : allLess 60 (one data 22) = true :=
  append_tests (m := 40) (n := 20) part23_40 (by decide +kernel)

private theorem part23_80 : allLess 80 (one data 22) = true :=
  append_tests (m := 60) (n := 20) part23_60 (by decide +kernel)

private theorem part23_100 : allLess 100 (one data 22) = true :=
  append_tests (m := 80) (n := 20) part23_80 (by decide +kernel)

private theorem part23_120 : allLess 120 (one data 22) = true :=
  append_tests (m := 100) (n := 20) part23_100 (by decide +kernel)

private theorem part23_140 : allLess 140 (one data 22) = true :=
  append_tests (m := 120) (n := 20) part23_120 (by decide +kernel)

private theorem part23_160 : allLess 160 (one data 22) = true :=
  append_tests (m := 140) (n := 20) part23_140 (by decide +kernel)

private theorem part23_180 : allLess 180 (one data 22) = true :=
  append_tests (m := 160) (n := 20) part23_160 (by decide +kernel)

private theorem part23_200 : allLess 200 (one data 22) = true :=
  append_tests (m := 180) (n := 20) part23_180 (by decide +kernel)

private theorem part23_220 : allLess 220 (one data 22) = true :=
  append_tests (m := 200) (n := 20) part23_200 (by decide +kernel)

private theorem part23_240 : allLess 240 (one data 22) = true :=
  append_tests (m := 220) (n := 20) part23_220 (by decide +kernel)

private theorem part23_260 : allLess 260 (one data 22) = true :=
  append_tests (m := 240) (n := 20) part23_240 (by decide +kernel)

private theorem part23_280 : allLess 280 (one data 22) = true :=
  append_tests (m := 260) (n := 20) part23_260 (by decide +kernel)

private theorem part23_300 : allLess 300 (one data 22) = true :=
  append_tests (m := 280) (n := 20) part23_280 (by decide +kernel)

private theorem part23_320 : allLess 320 (one data 22) = true :=
  append_tests (m := 300) (n := 20) part23_300 (by decide +kernel)

private theorem part23_340 : allLess 340 (one data 22) = true :=
  append_tests (m := 320) (n := 20) part23_320 (by decide +kernel)

private theorem part23_360 : allLess 360 (one data 22) = true :=
  append_tests (m := 340) (n := 20) part23_340 (by decide +kernel)

private theorem part23_380 : allLess 380 (one data 22) = true :=
  append_tests (m := 360) (n := 20) part23_360 (by decide +kernel)

private theorem part23_400 : allLess 400 (one data 22) = true :=
  append_tests (m := 380) (n := 20) part23_380 (by decide +kernel)

private theorem part23_420 : allLess 420 (one data 22) = true :=
  append_tests (m := 400) (n := 20) part23_400 (by decide +kernel)

private theorem part23_440 : allLess 440 (one data 22) = true :=
  append_tests (m := 420) (n := 20) part23_420 (by decide +kernel)

private theorem part23_455 : allLess 455 (one data 22) = true :=
  append_tests (m := 440) (n := 15) part23_440 (by decide +kernel)

theorem checked23 : Earlier data 23 := by
  apply Earlier.next checked22
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part23_455⟩

#print axioms checked23
end Bounds112.Finite
