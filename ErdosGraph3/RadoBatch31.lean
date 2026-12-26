import ErdosGraph3.RadoBatch29

/-!
# Verification through independence bound 31
-/

namespace Bounds112.Finite

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

private theorem part30_20 : allLess 20 (one data 29) = true :=
  by decide +kernel

private theorem part30_40 : allLess 40 (one data 29) = true :=
  append_tests (m := 20) (n := 20) part30_20 (by decide +kernel)

private theorem part30_60 : allLess 60 (one data 29) = true :=
  append_tests (m := 40) (n := 20) part30_40 (by decide +kernel)

private theorem part30_80 : allLess 80 (one data 29) = true :=
  append_tests (m := 60) (n := 20) part30_60 (by decide +kernel)

private theorem part30_100 : allLess 100 (one data 29) = true :=
  append_tests (m := 80) (n := 20) part30_80 (by decide +kernel)

private theorem part30_120 : allLess 120 (one data 29) = true :=
  append_tests (m := 100) (n := 20) part30_100 (by decide +kernel)

private theorem part30_140 : allLess 140 (one data 29) = true :=
  append_tests (m := 120) (n := 20) part30_120 (by decide +kernel)

private theorem part30_160 : allLess 160 (one data 29) = true :=
  append_tests (m := 140) (n := 20) part30_140 (by decide +kernel)

private theorem part30_180 : allLess 180 (one data 29) = true :=
  append_tests (m := 160) (n := 20) part30_160 (by decide +kernel)

private theorem part30_200 : allLess 200 (one data 29) = true :=
  append_tests (m := 180) (n := 20) part30_180 (by decide +kernel)

private theorem part30_220 : allLess 220 (one data 29) = true :=
  append_tests (m := 200) (n := 20) part30_200 (by decide +kernel)

private theorem part30_240 : allLess 240 (one data 29) = true :=
  append_tests (m := 220) (n := 20) part30_220 (by decide +kernel)

private theorem part30_260 : allLess 260 (one data 29) = true :=
  append_tests (m := 240) (n := 20) part30_240 (by decide +kernel)

private theorem part30_280 : allLess 280 (one data 29) = true :=
  append_tests (m := 260) (n := 20) part30_260 (by decide +kernel)

private theorem part30_300 : allLess 300 (one data 29) = true :=
  append_tests (m := 280) (n := 20) part30_280 (by decide +kernel)

private theorem part30_320 : allLess 320 (one data 29) = true :=
  append_tests (m := 300) (n := 20) part30_300 (by decide +kernel)

private theorem part30_340 : allLess 340 (one data 29) = true :=
  append_tests (m := 320) (n := 20) part30_320 (by decide +kernel)

private theorem part30_360 : allLess 360 (one data 29) = true :=
  append_tests (m := 340) (n := 20) part30_340 (by decide +kernel)

private theorem part30_380 : allLess 380 (one data 29) = true :=
  append_tests (m := 360) (n := 20) part30_360 (by decide +kernel)

private theorem part30_400 : allLess 400 (one data 29) = true :=
  append_tests (m := 380) (n := 20) part30_380 (by decide +kernel)

private theorem part30_420 : allLess 420 (one data 29) = true :=
  append_tests (m := 400) (n := 20) part30_400 (by decide +kernel)

private theorem part30_440 : allLess 440 (one data 29) = true :=
  append_tests (m := 420) (n := 20) part30_420 (by decide +kernel)

private theorem part30_460 : allLess 460 (one data 29) = true :=
  append_tests (m := 440) (n := 20) part30_440 (by decide +kernel)

private theorem part30_480 : allLess 480 (one data 29) = true :=
  append_tests (m := 460) (n := 20) part30_460 (by decide +kernel)

private theorem part30_500 : allLess 500 (one data 29) = true :=
  append_tests (m := 480) (n := 20) part30_480 (by decide +kernel)

private theorem part30_520 : allLess 520 (one data 29) = true :=
  append_tests (m := 500) (n := 20) part30_500 (by decide +kernel)

private theorem part30_540 : allLess 540 (one data 29) = true :=
  append_tests (m := 520) (n := 20) part30_520 (by decide +kernel)

private theorem part30_560 : allLess 560 (one data 29) = true :=
  append_tests (m := 540) (n := 20) part30_540 (by decide +kernel)

private theorem part30_580 : allLess 580 (one data 29) = true :=
  append_tests (m := 560) (n := 20) part30_560 (by decide +kernel)

private theorem part30_600 : allLess 600 (one data 29) = true :=
  append_tests (m := 580) (n := 20) part30_580 (by decide +kernel)

private theorem part30_620 : allLess 620 (one data 29) = true :=
  append_tests (m := 600) (n := 20) part30_600 (by decide +kernel)

private theorem part30_640 : allLess 640 (one data 29) = true :=
  append_tests (m := 620) (n := 20) part30_620 (by decide +kernel)

private theorem part30_660 : allLess 660 (one data 29) = true :=
  append_tests (m := 640) (n := 20) part30_640 (by decide +kernel)

private theorem part30_680 : allLess 680 (one data 29) = true :=
  append_tests (m := 660) (n := 20) part30_660 (by decide +kernel)

private theorem part30_700 : allLess 700 (one data 29) = true :=
  append_tests (m := 680) (n := 20) part30_680 (by decide +kernel)

private theorem part30_720 : allLess 720 (one data 29) = true :=
  append_tests (m := 700) (n := 20) part30_700 (by decide +kernel)

private theorem part30_740 : allLess 740 (one data 29) = true :=
  append_tests (m := 720) (n := 20) part30_720 (by decide +kernel)

private theorem part30_748 : allLess 748 (one data 29) = true :=
  append_tests (m := 740) (n := 8) part30_740 (by decide +kernel)

theorem checked30 : Earlier data 30 := by
  apply Earlier.next checked29
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part30_748⟩

private theorem part31_20 : allLess 20 (one data 30) = true :=
  by decide +kernel

private theorem part31_40 : allLess 40 (one data 30) = true :=
  append_tests (m := 20) (n := 20) part31_20 (by decide +kernel)

private theorem part31_60 : allLess 60 (one data 30) = true :=
  append_tests (m := 40) (n := 20) part31_40 (by decide +kernel)

private theorem part31_80 : allLess 80 (one data 30) = true :=
  append_tests (m := 60) (n := 20) part31_60 (by decide +kernel)

private theorem part31_100 : allLess 100 (one data 30) = true :=
  append_tests (m := 80) (n := 20) part31_80 (by decide +kernel)

private theorem part31_120 : allLess 120 (one data 30) = true :=
  append_tests (m := 100) (n := 20) part31_100 (by decide +kernel)

private theorem part31_140 : allLess 140 (one data 30) = true :=
  append_tests (m := 120) (n := 20) part31_120 (by decide +kernel)

private theorem part31_160 : allLess 160 (one data 30) = true :=
  append_tests (m := 140) (n := 20) part31_140 (by decide +kernel)

private theorem part31_180 : allLess 180 (one data 30) = true :=
  append_tests (m := 160) (n := 20) part31_160 (by decide +kernel)

private theorem part31_200 : allLess 200 (one data 30) = true :=
  append_tests (m := 180) (n := 20) part31_180 (by decide +kernel)

private theorem part31_220 : allLess 220 (one data 30) = true :=
  append_tests (m := 200) (n := 20) part31_200 (by decide +kernel)

private theorem part31_240 : allLess 240 (one data 30) = true :=
  append_tests (m := 220) (n := 20) part31_220 (by decide +kernel)

private theorem part31_260 : allLess 260 (one data 30) = true :=
  append_tests (m := 240) (n := 20) part31_240 (by decide +kernel)

private theorem part31_280 : allLess 280 (one data 30) = true :=
  append_tests (m := 260) (n := 20) part31_260 (by decide +kernel)

private theorem part31_300 : allLess 300 (one data 30) = true :=
  append_tests (m := 280) (n := 20) part31_280 (by decide +kernel)

private theorem part31_320 : allLess 320 (one data 30) = true :=
  append_tests (m := 300) (n := 20) part31_300 (by decide +kernel)

private theorem part31_340 : allLess 340 (one data 30) = true :=
  append_tests (m := 320) (n := 20) part31_320 (by decide +kernel)

private theorem part31_360 : allLess 360 (one data 30) = true :=
  append_tests (m := 340) (n := 20) part31_340 (by decide +kernel)

private theorem part31_380 : allLess 380 (one data 30) = true :=
  append_tests (m := 360) (n := 20) part31_360 (by decide +kernel)

private theorem part31_400 : allLess 400 (one data 30) = true :=
  append_tests (m := 380) (n := 20) part31_380 (by decide +kernel)

private theorem part31_420 : allLess 420 (one data 30) = true :=
  append_tests (m := 400) (n := 20) part31_400 (by decide +kernel)

private theorem part31_440 : allLess 440 (one data 30) = true :=
  append_tests (m := 420) (n := 20) part31_420 (by decide +kernel)

private theorem part31_460 : allLess 460 (one data 30) = true :=
  append_tests (m := 440) (n := 20) part31_440 (by decide +kernel)

private theorem part31_480 : allLess 480 (one data 30) = true :=
  append_tests (m := 460) (n := 20) part31_460 (by decide +kernel)

private theorem part31_500 : allLess 500 (one data 30) = true :=
  append_tests (m := 480) (n := 20) part31_480 (by decide +kernel)

private theorem part31_520 : allLess 520 (one data 30) = true :=
  append_tests (m := 500) (n := 20) part31_500 (by decide +kernel)

private theorem part31_540 : allLess 540 (one data 30) = true :=
  append_tests (m := 520) (n := 20) part31_520 (by decide +kernel)

private theorem part31_560 : allLess 560 (one data 30) = true :=
  append_tests (m := 540) (n := 20) part31_540 (by decide +kernel)

private theorem part31_580 : allLess 580 (one data 30) = true :=
  append_tests (m := 560) (n := 20) part31_560 (by decide +kernel)

private theorem part31_600 : allLess 600 (one data 30) = true :=
  append_tests (m := 580) (n := 20) part31_580 (by decide +kernel)

private theorem part31_620 : allLess 620 (one data 30) = true :=
  append_tests (m := 600) (n := 20) part31_600 (by decide +kernel)

private theorem part31_640 : allLess 640 (one data 30) = true :=
  append_tests (m := 620) (n := 20) part31_620 (by decide +kernel)

private theorem part31_660 : allLess 660 (one data 30) = true :=
  append_tests (m := 640) (n := 20) part31_640 (by decide +kernel)

private theorem part31_680 : allLess 680 (one data 30) = true :=
  append_tests (m := 660) (n := 20) part31_660 (by decide +kernel)

private theorem part31_700 : allLess 700 (one data 30) = true :=
  append_tests (m := 680) (n := 20) part31_680 (by decide +kernel)

private theorem part31_720 : allLess 720 (one data 30) = true :=
  append_tests (m := 700) (n := 20) part31_700 (by decide +kernel)

private theorem part31_740 : allLess 740 (one data 30) = true :=
  append_tests (m := 720) (n := 20) part31_720 (by decide +kernel)

private theorem part31_760 : allLess 760 (one data 30) = true :=
  append_tests (m := 740) (n := 20) part31_740 (by decide +kernel)

private theorem part31_780 : allLess 780 (one data 30) = true :=
  append_tests (m := 760) (n := 20) part31_760 (by decide +kernel)

private theorem part31_795 : allLess 795 (one data 30) = true :=
  append_tests (m := 780) (n := 15) part31_780 (by decide +kernel)

theorem checked31 : Earlier data 31 := by
  apply Earlier.next checked30
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part31_795⟩

#print axioms checked31
end Bounds112.Finite
