import ErdosGraph3.RadoBatch26

/-!
# Verification through independence bound 29
-/

namespace Bounds112.Finite

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

private theorem part27_20 : allLess 20 (one data 26) = true :=
  by decide +kernel

private theorem part27_40 : allLess 40 (one data 26) = true :=
  append_tests (m := 20) (n := 20) part27_20 (by decide +kernel)

private theorem part27_60 : allLess 60 (one data 26) = true :=
  append_tests (m := 40) (n := 20) part27_40 (by decide +kernel)

private theorem part27_80 : allLess 80 (one data 26) = true :=
  append_tests (m := 60) (n := 20) part27_60 (by decide +kernel)

private theorem part27_100 : allLess 100 (one data 26) = true :=
  append_tests (m := 80) (n := 20) part27_80 (by decide +kernel)

private theorem part27_120 : allLess 120 (one data 26) = true :=
  append_tests (m := 100) (n := 20) part27_100 (by decide +kernel)

private theorem part27_140 : allLess 140 (one data 26) = true :=
  append_tests (m := 120) (n := 20) part27_120 (by decide +kernel)

private theorem part27_160 : allLess 160 (one data 26) = true :=
  append_tests (m := 140) (n := 20) part27_140 (by decide +kernel)

private theorem part27_180 : allLess 180 (one data 26) = true :=
  append_tests (m := 160) (n := 20) part27_160 (by decide +kernel)

private theorem part27_200 : allLess 200 (one data 26) = true :=
  append_tests (m := 180) (n := 20) part27_180 (by decide +kernel)

private theorem part27_220 : allLess 220 (one data 26) = true :=
  append_tests (m := 200) (n := 20) part27_200 (by decide +kernel)

private theorem part27_240 : allLess 240 (one data 26) = true :=
  append_tests (m := 220) (n := 20) part27_220 (by decide +kernel)

private theorem part27_260 : allLess 260 (one data 26) = true :=
  append_tests (m := 240) (n := 20) part27_240 (by decide +kernel)

private theorem part27_280 : allLess 280 (one data 26) = true :=
  append_tests (m := 260) (n := 20) part27_260 (by decide +kernel)

private theorem part27_300 : allLess 300 (one data 26) = true :=
  append_tests (m := 280) (n := 20) part27_280 (by decide +kernel)

private theorem part27_320 : allLess 320 (one data 26) = true :=
  append_tests (m := 300) (n := 20) part27_300 (by decide +kernel)

private theorem part27_340 : allLess 340 (one data 26) = true :=
  append_tests (m := 320) (n := 20) part27_320 (by decide +kernel)

private theorem part27_360 : allLess 360 (one data 26) = true :=
  append_tests (m := 340) (n := 20) part27_340 (by decide +kernel)

private theorem part27_380 : allLess 380 (one data 26) = true :=
  append_tests (m := 360) (n := 20) part27_360 (by decide +kernel)

private theorem part27_400 : allLess 400 (one data 26) = true :=
  append_tests (m := 380) (n := 20) part27_380 (by decide +kernel)

private theorem part27_420 : allLess 420 (one data 26) = true :=
  append_tests (m := 400) (n := 20) part27_400 (by decide +kernel)

private theorem part27_440 : allLess 440 (one data 26) = true :=
  append_tests (m := 420) (n := 20) part27_420 (by decide +kernel)

private theorem part27_460 : allLess 460 (one data 26) = true :=
  append_tests (m := 440) (n := 20) part27_440 (by decide +kernel)

private theorem part27_480 : allLess 480 (one data 26) = true :=
  append_tests (m := 460) (n := 20) part27_460 (by decide +kernel)

private theorem part27_500 : allLess 500 (one data 26) = true :=
  append_tests (m := 480) (n := 20) part27_480 (by decide +kernel)

private theorem part27_520 : allLess 520 (one data 26) = true :=
  append_tests (m := 500) (n := 20) part27_500 (by decide +kernel)

private theorem part27_540 : allLess 540 (one data 26) = true :=
  append_tests (m := 520) (n := 20) part27_520 (by decide +kernel)

private theorem part27_560 : allLess 560 (one data 26) = true :=
  append_tests (m := 540) (n := 20) part27_540 (by decide +kernel)

private theorem part27_580 : allLess 580 (one data 26) = true :=
  append_tests (m := 560) (n := 20) part27_560 (by decide +kernel)

private theorem part27_600 : allLess 600 (one data 26) = true :=
  append_tests (m := 580) (n := 20) part27_580 (by decide +kernel)

private theorem part27_614 : allLess 614 (one data 26) = true :=
  append_tests (m := 600) (n := 14) part27_600 (by decide +kernel)

theorem checked27 : Earlier data 27 := by
  apply Earlier.next checked26
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part27_614⟩

private theorem part28_20 : allLess 20 (one data 27) = true :=
  by decide +kernel

private theorem part28_40 : allLess 40 (one data 27) = true :=
  append_tests (m := 20) (n := 20) part28_20 (by decide +kernel)

private theorem part28_60 : allLess 60 (one data 27) = true :=
  append_tests (m := 40) (n := 20) part28_40 (by decide +kernel)

private theorem part28_80 : allLess 80 (one data 27) = true :=
  append_tests (m := 60) (n := 20) part28_60 (by decide +kernel)

private theorem part28_100 : allLess 100 (one data 27) = true :=
  append_tests (m := 80) (n := 20) part28_80 (by decide +kernel)

private theorem part28_120 : allLess 120 (one data 27) = true :=
  append_tests (m := 100) (n := 20) part28_100 (by decide +kernel)

private theorem part28_140 : allLess 140 (one data 27) = true :=
  append_tests (m := 120) (n := 20) part28_120 (by decide +kernel)

private theorem part28_160 : allLess 160 (one data 27) = true :=
  append_tests (m := 140) (n := 20) part28_140 (by decide +kernel)

private theorem part28_180 : allLess 180 (one data 27) = true :=
  append_tests (m := 160) (n := 20) part28_160 (by decide +kernel)

private theorem part28_200 : allLess 200 (one data 27) = true :=
  append_tests (m := 180) (n := 20) part28_180 (by decide +kernel)

private theorem part28_220 : allLess 220 (one data 27) = true :=
  append_tests (m := 200) (n := 20) part28_200 (by decide +kernel)

private theorem part28_240 : allLess 240 (one data 27) = true :=
  append_tests (m := 220) (n := 20) part28_220 (by decide +kernel)

private theorem part28_260 : allLess 260 (one data 27) = true :=
  append_tests (m := 240) (n := 20) part28_240 (by decide +kernel)

private theorem part28_280 : allLess 280 (one data 27) = true :=
  append_tests (m := 260) (n := 20) part28_260 (by decide +kernel)

private theorem part28_300 : allLess 300 (one data 27) = true :=
  append_tests (m := 280) (n := 20) part28_280 (by decide +kernel)

private theorem part28_320 : allLess 320 (one data 27) = true :=
  append_tests (m := 300) (n := 20) part28_300 (by decide +kernel)

private theorem part28_340 : allLess 340 (one data 27) = true :=
  append_tests (m := 320) (n := 20) part28_320 (by decide +kernel)

private theorem part28_360 : allLess 360 (one data 27) = true :=
  append_tests (m := 340) (n := 20) part28_340 (by decide +kernel)

private theorem part28_380 : allLess 380 (one data 27) = true :=
  append_tests (m := 360) (n := 20) part28_360 (by decide +kernel)

private theorem part28_400 : allLess 400 (one data 27) = true :=
  append_tests (m := 380) (n := 20) part28_380 (by decide +kernel)

private theorem part28_420 : allLess 420 (one data 27) = true :=
  append_tests (m := 400) (n := 20) part28_400 (by decide +kernel)

private theorem part28_440 : allLess 440 (one data 27) = true :=
  append_tests (m := 420) (n := 20) part28_420 (by decide +kernel)

private theorem part28_460 : allLess 460 (one data 27) = true :=
  append_tests (m := 440) (n := 20) part28_440 (by decide +kernel)

private theorem part28_480 : allLess 480 (one data 27) = true :=
  append_tests (m := 460) (n := 20) part28_460 (by decide +kernel)

private theorem part28_500 : allLess 500 (one data 27) = true :=
  append_tests (m := 480) (n := 20) part28_480 (by decide +kernel)

private theorem part28_520 : allLess 520 (one data 27) = true :=
  append_tests (m := 500) (n := 20) part28_500 (by decide +kernel)

private theorem part28_540 : allLess 540 (one data 27) = true :=
  append_tests (m := 520) (n := 20) part28_520 (by decide +kernel)

private theorem part28_560 : allLess 560 (one data 27) = true :=
  append_tests (m := 540) (n := 20) part28_540 (by decide +kernel)

private theorem part28_580 : allLess 580 (one data 27) = true :=
  append_tests (m := 560) (n := 20) part28_560 (by decide +kernel)

private theorem part28_600 : allLess 600 (one data 27) = true :=
  append_tests (m := 580) (n := 20) part28_580 (by decide +kernel)

private theorem part28_620 : allLess 620 (one data 27) = true :=
  append_tests (m := 600) (n := 20) part28_600 (by decide +kernel)

private theorem part28_640 : allLess 640 (one data 27) = true :=
  append_tests (m := 620) (n := 20) part28_620 (by decide +kernel)

private theorem part28_657 : allLess 657 (one data 27) = true :=
  append_tests (m := 640) (n := 17) part28_640 (by decide +kernel)

theorem checked28 : Earlier data 28 := by
  apply Earlier.next checked27
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part28_657⟩

private theorem part29_20 : allLess 20 (one data 28) = true :=
  by decide +kernel

private theorem part29_40 : allLess 40 (one data 28) = true :=
  append_tests (m := 20) (n := 20) part29_20 (by decide +kernel)

private theorem part29_60 : allLess 60 (one data 28) = true :=
  append_tests (m := 40) (n := 20) part29_40 (by decide +kernel)

private theorem part29_80 : allLess 80 (one data 28) = true :=
  append_tests (m := 60) (n := 20) part29_60 (by decide +kernel)

private theorem part29_100 : allLess 100 (one data 28) = true :=
  append_tests (m := 80) (n := 20) part29_80 (by decide +kernel)

private theorem part29_120 : allLess 120 (one data 28) = true :=
  append_tests (m := 100) (n := 20) part29_100 (by decide +kernel)

private theorem part29_140 : allLess 140 (one data 28) = true :=
  append_tests (m := 120) (n := 20) part29_120 (by decide +kernel)

private theorem part29_160 : allLess 160 (one data 28) = true :=
  append_tests (m := 140) (n := 20) part29_140 (by decide +kernel)

private theorem part29_180 : allLess 180 (one data 28) = true :=
  append_tests (m := 160) (n := 20) part29_160 (by decide +kernel)

private theorem part29_200 : allLess 200 (one data 28) = true :=
  append_tests (m := 180) (n := 20) part29_180 (by decide +kernel)

private theorem part29_220 : allLess 220 (one data 28) = true :=
  append_tests (m := 200) (n := 20) part29_200 (by decide +kernel)

private theorem part29_240 : allLess 240 (one data 28) = true :=
  append_tests (m := 220) (n := 20) part29_220 (by decide +kernel)

private theorem part29_260 : allLess 260 (one data 28) = true :=
  append_tests (m := 240) (n := 20) part29_240 (by decide +kernel)

private theorem part29_280 : allLess 280 (one data 28) = true :=
  append_tests (m := 260) (n := 20) part29_260 (by decide +kernel)

private theorem part29_300 : allLess 300 (one data 28) = true :=
  append_tests (m := 280) (n := 20) part29_280 (by decide +kernel)

private theorem part29_320 : allLess 320 (one data 28) = true :=
  append_tests (m := 300) (n := 20) part29_300 (by decide +kernel)

private theorem part29_340 : allLess 340 (one data 28) = true :=
  append_tests (m := 320) (n := 20) part29_320 (by decide +kernel)

private theorem part29_360 : allLess 360 (one data 28) = true :=
  append_tests (m := 340) (n := 20) part29_340 (by decide +kernel)

private theorem part29_380 : allLess 380 (one data 28) = true :=
  append_tests (m := 360) (n := 20) part29_360 (by decide +kernel)

private theorem part29_400 : allLess 400 (one data 28) = true :=
  append_tests (m := 380) (n := 20) part29_380 (by decide +kernel)

private theorem part29_420 : allLess 420 (one data 28) = true :=
  append_tests (m := 400) (n := 20) part29_400 (by decide +kernel)

private theorem part29_440 : allLess 440 (one data 28) = true :=
  append_tests (m := 420) (n := 20) part29_420 (by decide +kernel)

private theorem part29_460 : allLess 460 (one data 28) = true :=
  append_tests (m := 440) (n := 20) part29_440 (by decide +kernel)

private theorem part29_480 : allLess 480 (one data 28) = true :=
  append_tests (m := 460) (n := 20) part29_460 (by decide +kernel)

private theorem part29_500 : allLess 500 (one data 28) = true :=
  append_tests (m := 480) (n := 20) part29_480 (by decide +kernel)

private theorem part29_520 : allLess 520 (one data 28) = true :=
  append_tests (m := 500) (n := 20) part29_500 (by decide +kernel)

private theorem part29_540 : allLess 540 (one data 28) = true :=
  append_tests (m := 520) (n := 20) part29_520 (by decide +kernel)

private theorem part29_560 : allLess 560 (one data 28) = true :=
  append_tests (m := 540) (n := 20) part29_540 (by decide +kernel)

private theorem part29_580 : allLess 580 (one data 28) = true :=
  append_tests (m := 560) (n := 20) part29_560 (by decide +kernel)

private theorem part29_600 : allLess 600 (one data 28) = true :=
  append_tests (m := 580) (n := 20) part29_580 (by decide +kernel)

private theorem part29_620 : allLess 620 (one data 28) = true :=
  append_tests (m := 600) (n := 20) part29_600 (by decide +kernel)

private theorem part29_640 : allLess 640 (one data 28) = true :=
  append_tests (m := 620) (n := 20) part29_620 (by decide +kernel)

private theorem part29_660 : allLess 660 (one data 28) = true :=
  append_tests (m := 640) (n := 20) part29_640 (by decide +kernel)

private theorem part29_680 : allLess 680 (one data 28) = true :=
  append_tests (m := 660) (n := 20) part29_660 (by decide +kernel)

private theorem part29_700 : allLess 700 (one data 28) = true :=
  append_tests (m := 680) (n := 20) part29_680 (by decide +kernel)

private theorem part29_701 : allLess 701 (one data 28) = true :=
  append_tests (m := 700) (n := 1) part29_700 (by decide +kernel)

theorem checked29 : Earlier data 29 := by
  apply Earlier.next checked28
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part29_701⟩

#print axioms checked29
end Bounds112.Finite
