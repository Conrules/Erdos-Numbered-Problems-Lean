import ErdosGraph3.RadoBatch23

/-!
# Verification through independence bound 26
-/

namespace Bounds112.Finite

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

/-- Combining short intervals avoids reducing an entire row at once. -/
theorem append_tests {m n : ℕ} {f : ℕ → Bool}
    (a : allLess m f = true)
    (b : allLess n (fun i => f (m+i)) = true) :
    allLess (m+n) f = true := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [allLess,Bool.and_eq_true] at b
    rw [Nat.add_succ,allLess,Bool.and_eq_true]
    exact ⟨b.1,ih b.2⟩

private theorem part24_20 : allLess 20 (one data 23) = true :=
  by decide +kernel

private theorem part24_40 : allLess 40 (one data 23) = true :=
  append_tests (m := 20) (n := 20) part24_20 (by decide +kernel)

private theorem part24_60 : allLess 60 (one data 23) = true :=
  append_tests (m := 40) (n := 20) part24_40 (by decide +kernel)

private theorem part24_80 : allLess 80 (one data 23) = true :=
  append_tests (m := 60) (n := 20) part24_60 (by decide +kernel)

private theorem part24_100 : allLess 100 (one data 23) = true :=
  append_tests (m := 80) (n := 20) part24_80 (by decide +kernel)

private theorem part24_120 : allLess 120 (one data 23) = true :=
  append_tests (m := 100) (n := 20) part24_100 (by decide +kernel)

private theorem part24_140 : allLess 140 (one data 23) = true :=
  append_tests (m := 120) (n := 20) part24_120 (by decide +kernel)

private theorem part24_160 : allLess 160 (one data 23) = true :=
  append_tests (m := 140) (n := 20) part24_140 (by decide +kernel)

private theorem part24_180 : allLess 180 (one data 23) = true :=
  append_tests (m := 160) (n := 20) part24_160 (by decide +kernel)

private theorem part24_200 : allLess 200 (one data 23) = true :=
  append_tests (m := 180) (n := 20) part24_180 (by decide +kernel)

private theorem part24_220 : allLess 220 (one data 23) = true :=
  append_tests (m := 200) (n := 20) part24_200 (by decide +kernel)

private theorem part24_240 : allLess 240 (one data 23) = true :=
  append_tests (m := 220) (n := 20) part24_220 (by decide +kernel)

private theorem part24_260 : allLess 260 (one data 23) = true :=
  append_tests (m := 240) (n := 20) part24_240 (by decide +kernel)

private theorem part24_280 : allLess 280 (one data 23) = true :=
  append_tests (m := 260) (n := 20) part24_260 (by decide +kernel)

private theorem part24_300 : allLess 300 (one data 23) = true :=
  append_tests (m := 280) (n := 20) part24_280 (by decide +kernel)

private theorem part24_320 : allLess 320 (one data 23) = true :=
  append_tests (m := 300) (n := 20) part24_300 (by decide +kernel)

private theorem part24_340 : allLess 340 (one data 23) = true :=
  append_tests (m := 320) (n := 20) part24_320 (by decide +kernel)

private theorem part24_360 : allLess 360 (one data 23) = true :=
  append_tests (m := 340) (n := 20) part24_340 (by decide +kernel)

private theorem part24_380 : allLess 380 (one data 23) = true :=
  append_tests (m := 360) (n := 20) part24_360 (by decide +kernel)

private theorem part24_400 : allLess 400 (one data 23) = true :=
  append_tests (m := 380) (n := 20) part24_380 (by decide +kernel)

private theorem part24_420 : allLess 420 (one data 23) = true :=
  append_tests (m := 400) (n := 20) part24_400 (by decide +kernel)

private theorem part24_440 : allLess 440 (one data 23) = true :=
  append_tests (m := 420) (n := 20) part24_420 (by decide +kernel)

private theorem part24_460 : allLess 460 (one data 23) = true :=
  append_tests (m := 440) (n := 20) part24_440 (by decide +kernel)

private theorem part24_480 : allLess 480 (one data 23) = true :=
  append_tests (m := 460) (n := 20) part24_460 (by decide +kernel)

private theorem part24_493 : allLess 493 (one data 23) = true :=
  append_tests (m := 480) (n := 13) part24_480 (by decide +kernel)

theorem checked24 : Earlier data 24 := by
  apply Earlier.next checked23
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part24_493⟩

private theorem part25_20 : allLess 20 (one data 24) = true :=
  by decide +kernel

private theorem part25_40 : allLess 40 (one data 24) = true :=
  append_tests (m := 20) (n := 20) part25_20 (by decide +kernel)

private theorem part25_60 : allLess 60 (one data 24) = true :=
  append_tests (m := 40) (n := 20) part25_40 (by decide +kernel)

private theorem part25_80 : allLess 80 (one data 24) = true :=
  append_tests (m := 60) (n := 20) part25_60 (by decide +kernel)

private theorem part25_100 : allLess 100 (one data 24) = true :=
  append_tests (m := 80) (n := 20) part25_80 (by decide +kernel)

private theorem part25_120 : allLess 120 (one data 24) = true :=
  append_tests (m := 100) (n := 20) part25_100 (by decide +kernel)

private theorem part25_140 : allLess 140 (one data 24) = true :=
  append_tests (m := 120) (n := 20) part25_120 (by decide +kernel)

private theorem part25_160 : allLess 160 (one data 24) = true :=
  append_tests (m := 140) (n := 20) part25_140 (by decide +kernel)

private theorem part25_180 : allLess 180 (one data 24) = true :=
  append_tests (m := 160) (n := 20) part25_160 (by decide +kernel)

private theorem part25_200 : allLess 200 (one data 24) = true :=
  append_tests (m := 180) (n := 20) part25_180 (by decide +kernel)

private theorem part25_220 : allLess 220 (one data 24) = true :=
  append_tests (m := 200) (n := 20) part25_200 (by decide +kernel)

private theorem part25_240 : allLess 240 (one data 24) = true :=
  append_tests (m := 220) (n := 20) part25_220 (by decide +kernel)

private theorem part25_260 : allLess 260 (one data 24) = true :=
  append_tests (m := 240) (n := 20) part25_240 (by decide +kernel)

private theorem part25_280 : allLess 280 (one data 24) = true :=
  append_tests (m := 260) (n := 20) part25_260 (by decide +kernel)

private theorem part25_300 : allLess 300 (one data 24) = true :=
  append_tests (m := 280) (n := 20) part25_280 (by decide +kernel)

private theorem part25_320 : allLess 320 (one data 24) = true :=
  append_tests (m := 300) (n := 20) part25_300 (by decide +kernel)

private theorem part25_340 : allLess 340 (one data 24) = true :=
  append_tests (m := 320) (n := 20) part25_320 (by decide +kernel)

private theorem part25_360 : allLess 360 (one data 24) = true :=
  append_tests (m := 340) (n := 20) part25_340 (by decide +kernel)

private theorem part25_380 : allLess 380 (one data 24) = true :=
  append_tests (m := 360) (n := 20) part25_360 (by decide +kernel)

private theorem part25_400 : allLess 400 (one data 24) = true :=
  append_tests (m := 380) (n := 20) part25_380 (by decide +kernel)

private theorem part25_420 : allLess 420 (one data 24) = true :=
  append_tests (m := 400) (n := 20) part25_400 (by decide +kernel)

private theorem part25_440 : allLess 440 (one data 24) = true :=
  append_tests (m := 420) (n := 20) part25_420 (by decide +kernel)

private theorem part25_460 : allLess 460 (one data 24) = true :=
  append_tests (m := 440) (n := 20) part25_440 (by decide +kernel)

private theorem part25_480 : allLess 480 (one data 24) = true :=
  append_tests (m := 460) (n := 20) part25_460 (by decide +kernel)

private theorem part25_500 : allLess 500 (one data 24) = true :=
  append_tests (m := 480) (n := 20) part25_480 (by decide +kernel)

private theorem part25_520 : allLess 520 (one data 24) = true :=
  append_tests (m := 500) (n := 20) part25_500 (by decide +kernel)

private theorem part25_532 : allLess 532 (one data 24) = true :=
  append_tests (m := 520) (n := 12) part25_520 (by decide +kernel)

theorem checked25 : Earlier data 25 := by
  apply Earlier.next checked24
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part25_532⟩

private theorem part26_20 : allLess 20 (one data 25) = true :=
  by decide +kernel

private theorem part26_40 : allLess 40 (one data 25) = true :=
  append_tests (m := 20) (n := 20) part26_20 (by decide +kernel)

private theorem part26_60 : allLess 60 (one data 25) = true :=
  append_tests (m := 40) (n := 20) part26_40 (by decide +kernel)

private theorem part26_80 : allLess 80 (one data 25) = true :=
  append_tests (m := 60) (n := 20) part26_60 (by decide +kernel)

private theorem part26_100 : allLess 100 (one data 25) = true :=
  append_tests (m := 80) (n := 20) part26_80 (by decide +kernel)

private theorem part26_120 : allLess 120 (one data 25) = true :=
  append_tests (m := 100) (n := 20) part26_100 (by decide +kernel)

private theorem part26_140 : allLess 140 (one data 25) = true :=
  append_tests (m := 120) (n := 20) part26_120 (by decide +kernel)

private theorem part26_160 : allLess 160 (one data 25) = true :=
  append_tests (m := 140) (n := 20) part26_140 (by decide +kernel)

private theorem part26_180 : allLess 180 (one data 25) = true :=
  append_tests (m := 160) (n := 20) part26_160 (by decide +kernel)

private theorem part26_200 : allLess 200 (one data 25) = true :=
  append_tests (m := 180) (n := 20) part26_180 (by decide +kernel)

private theorem part26_220 : allLess 220 (one data 25) = true :=
  append_tests (m := 200) (n := 20) part26_200 (by decide +kernel)

private theorem part26_240 : allLess 240 (one data 25) = true :=
  append_tests (m := 220) (n := 20) part26_220 (by decide +kernel)

private theorem part26_260 : allLess 260 (one data 25) = true :=
  append_tests (m := 240) (n := 20) part26_240 (by decide +kernel)

private theorem part26_280 : allLess 280 (one data 25) = true :=
  append_tests (m := 260) (n := 20) part26_260 (by decide +kernel)

private theorem part26_300 : allLess 300 (one data 25) = true :=
  append_tests (m := 280) (n := 20) part26_280 (by decide +kernel)

private theorem part26_320 : allLess 320 (one data 25) = true :=
  append_tests (m := 300) (n := 20) part26_300 (by decide +kernel)

private theorem part26_340 : allLess 340 (one data 25) = true :=
  append_tests (m := 320) (n := 20) part26_320 (by decide +kernel)

private theorem part26_360 : allLess 360 (one data 25) = true :=
  append_tests (m := 340) (n := 20) part26_340 (by decide +kernel)

private theorem part26_380 : allLess 380 (one data 25) = true :=
  append_tests (m := 360) (n := 20) part26_360 (by decide +kernel)

private theorem part26_400 : allLess 400 (one data 25) = true :=
  append_tests (m := 380) (n := 20) part26_380 (by decide +kernel)

private theorem part26_420 : allLess 420 (one data 25) = true :=
  append_tests (m := 400) (n := 20) part26_400 (by decide +kernel)

private theorem part26_440 : allLess 440 (one data 25) = true :=
  append_tests (m := 420) (n := 20) part26_420 (by decide +kernel)

private theorem part26_460 : allLess 460 (one data 25) = true :=
  append_tests (m := 440) (n := 20) part26_440 (by decide +kernel)

private theorem part26_480 : allLess 480 (one data 25) = true :=
  append_tests (m := 460) (n := 20) part26_460 (by decide +kernel)

private theorem part26_500 : allLess 500 (one data 25) = true :=
  append_tests (m := 480) (n := 20) part26_480 (by decide +kernel)

private theorem part26_520 : allLess 520 (one data 25) = true :=
  append_tests (m := 500) (n := 20) part26_500 (by decide +kernel)

private theorem part26_540 : allLess 540 (one data 25) = true :=
  append_tests (m := 520) (n := 20) part26_520 (by decide +kernel)

private theorem part26_560 : allLess 560 (one data 25) = true :=
  append_tests (m := 540) (n := 20) part26_540 (by decide +kernel)

private theorem part26_572 : allLess 572 (one data 25) = true :=
  append_tests (m := 560) (n := 12) part26_560 (by decide +kernel)

theorem checked26 : Earlier data 26 := by
  apply Earlier.next checked25
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part26_572⟩

#print axioms checked26
end Bounds112.Finite
