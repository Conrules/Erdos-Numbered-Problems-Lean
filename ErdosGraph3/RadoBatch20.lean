import ErdosGraph3.RadoBatch16

/-!
# Verification through independence bound 20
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

private theorem part17_20 : allLess 20 (one data 16) = true :=
  by decide +kernel

private theorem part17_40 : allLess 40 (one data 16) = true :=
  append_tests (m := 20) (n := 20) part17_20 (by decide +kernel)

private theorem part17_60 : allLess 60 (one data 16) = true :=
  append_tests (m := 40) (n := 20) part17_40 (by decide +kernel)

private theorem part17_80 : allLess 80 (one data 16) = true :=
  append_tests (m := 60) (n := 20) part17_60 (by decide +kernel)

private theorem part17_100 : allLess 100 (one data 16) = true :=
  append_tests (m := 80) (n := 20) part17_80 (by decide +kernel)

private theorem part17_120 : allLess 120 (one data 16) = true :=
  append_tests (m := 100) (n := 20) part17_100 (by decide +kernel)

private theorem part17_140 : allLess 140 (one data 16) = true :=
  append_tests (m := 120) (n := 20) part17_120 (by decide +kernel)

private theorem part17_160 : allLess 160 (one data 16) = true :=
  append_tests (m := 140) (n := 20) part17_140 (by decide +kernel)

private theorem part17_180 : allLess 180 (one data 16) = true :=
  append_tests (m := 160) (n := 20) part17_160 (by decide +kernel)

private theorem part17_200 : allLess 200 (one data 16) = true :=
  append_tests (m := 180) (n := 20) part17_180 (by decide +kernel)

private theorem part17_220 : allLess 220 (one data 16) = true :=
  append_tests (m := 200) (n := 20) part17_200 (by decide +kernel)

private theorem part17_240 : allLess 240 (one data 16) = true :=
  append_tests (m := 220) (n := 20) part17_220 (by decide +kernel)

private theorem part17_260 : allLess 260 (one data 16) = true :=
  append_tests (m := 240) (n := 20) part17_240 (by decide +kernel)

private theorem part17_262 : allLess 262 (one data 16) = true :=
  append_tests (m := 260) (n := 2) part17_260 (by decide +kernel)

theorem checked17 : Earlier data 17 := by
  apply Earlier.next checked16
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part17_262⟩

private theorem part18_20 : allLess 20 (one data 17) = true :=
  by decide +kernel

private theorem part18_40 : allLess 40 (one data 17) = true :=
  append_tests (m := 20) (n := 20) part18_20 (by decide +kernel)

private theorem part18_60 : allLess 60 (one data 17) = true :=
  append_tests (m := 40) (n := 20) part18_40 (by decide +kernel)

private theorem part18_80 : allLess 80 (one data 17) = true :=
  append_tests (m := 60) (n := 20) part18_60 (by decide +kernel)

private theorem part18_100 : allLess 100 (one data 17) = true :=
  append_tests (m := 80) (n := 20) part18_80 (by decide +kernel)

private theorem part18_120 : allLess 120 (one data 17) = true :=
  append_tests (m := 100) (n := 20) part18_100 (by decide +kernel)

private theorem part18_140 : allLess 140 (one data 17) = true :=
  append_tests (m := 120) (n := 20) part18_120 (by decide +kernel)

private theorem part18_160 : allLess 160 (one data 17) = true :=
  append_tests (m := 140) (n := 20) part18_140 (by decide +kernel)

private theorem part18_180 : allLess 180 (one data 17) = true :=
  append_tests (m := 160) (n := 20) part18_160 (by decide +kernel)

private theorem part18_200 : allLess 200 (one data 17) = true :=
  append_tests (m := 180) (n := 20) part18_180 (by decide +kernel)

private theorem part18_220 : allLess 220 (one data 17) = true :=
  append_tests (m := 200) (n := 20) part18_200 (by decide +kernel)

private theorem part18_240 : allLess 240 (one data 17) = true :=
  append_tests (m := 220) (n := 20) part18_220 (by decide +kernel)

private theorem part18_260 : allLess 260 (one data 17) = true :=
  append_tests (m := 240) (n := 20) part18_240 (by decide +kernel)

private theorem part18_280 : allLess 280 (one data 17) = true :=
  append_tests (m := 260) (n := 20) part18_260 (by decide +kernel)

private theorem part18_291 : allLess 291 (one data 17) = true :=
  append_tests (m := 280) (n := 11) part18_280 (by decide +kernel)

theorem checked18 : Earlier data 18 := by
  apply Earlier.next checked17
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part18_291⟩

private theorem part19_20 : allLess 20 (one data 18) = true :=
  by decide +kernel

private theorem part19_40 : allLess 40 (one data 18) = true :=
  append_tests (m := 20) (n := 20) part19_20 (by decide +kernel)

private theorem part19_60 : allLess 60 (one data 18) = true :=
  append_tests (m := 40) (n := 20) part19_40 (by decide +kernel)

private theorem part19_80 : allLess 80 (one data 18) = true :=
  append_tests (m := 60) (n := 20) part19_60 (by decide +kernel)

private theorem part19_100 : allLess 100 (one data 18) = true :=
  append_tests (m := 80) (n := 20) part19_80 (by decide +kernel)

private theorem part19_120 : allLess 120 (one data 18) = true :=
  append_tests (m := 100) (n := 20) part19_100 (by decide +kernel)

private theorem part19_140 : allLess 140 (one data 18) = true :=
  append_tests (m := 120) (n := 20) part19_120 (by decide +kernel)

private theorem part19_160 : allLess 160 (one data 18) = true :=
  append_tests (m := 140) (n := 20) part19_140 (by decide +kernel)

private theorem part19_180 : allLess 180 (one data 18) = true :=
  append_tests (m := 160) (n := 20) part19_160 (by decide +kernel)

private theorem part19_200 : allLess 200 (one data 18) = true :=
  append_tests (m := 180) (n := 20) part19_180 (by decide +kernel)

private theorem part19_220 : allLess 220 (one data 18) = true :=
  append_tests (m := 200) (n := 20) part19_200 (by decide +kernel)

private theorem part19_240 : allLess 240 (one data 18) = true :=
  append_tests (m := 220) (n := 20) part19_220 (by decide +kernel)

private theorem part19_260 : allLess 260 (one data 18) = true :=
  append_tests (m := 240) (n := 20) part19_240 (by decide +kernel)

private theorem part19_280 : allLess 280 (one data 18) = true :=
  append_tests (m := 260) (n := 20) part19_260 (by decide +kernel)

private theorem part19_300 : allLess 300 (one data 18) = true :=
  append_tests (m := 280) (n := 20) part19_280 (by decide +kernel)

private theorem part19_320 : allLess 320 (one data 18) = true :=
  append_tests (m := 300) (n := 20) part19_300 (by decide +kernel)

theorem checked19 : Earlier data 19 := by
  apply Earlier.next checked18
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part19_320⟩

private theorem part20_20 : allLess 20 (one data 19) = true :=
  by decide +kernel

private theorem part20_40 : allLess 40 (one data 19) = true :=
  append_tests (m := 20) (n := 20) part20_20 (by decide +kernel)

private theorem part20_60 : allLess 60 (one data 19) = true :=
  append_tests (m := 40) (n := 20) part20_40 (by decide +kernel)

private theorem part20_80 : allLess 80 (one data 19) = true :=
  append_tests (m := 60) (n := 20) part20_60 (by decide +kernel)

private theorem part20_100 : allLess 100 (one data 19) = true :=
  append_tests (m := 80) (n := 20) part20_80 (by decide +kernel)

private theorem part20_120 : allLess 120 (one data 19) = true :=
  append_tests (m := 100) (n := 20) part20_100 (by decide +kernel)

private theorem part20_140 : allLess 140 (one data 19) = true :=
  append_tests (m := 120) (n := 20) part20_120 (by decide +kernel)

private theorem part20_160 : allLess 160 (one data 19) = true :=
  append_tests (m := 140) (n := 20) part20_140 (by decide +kernel)

private theorem part20_180 : allLess 180 (one data 19) = true :=
  append_tests (m := 160) (n := 20) part20_160 (by decide +kernel)

private theorem part20_200 : allLess 200 (one data 19) = true :=
  append_tests (m := 180) (n := 20) part20_180 (by decide +kernel)

private theorem part20_220 : allLess 220 (one data 19) = true :=
  append_tests (m := 200) (n := 20) part20_200 (by decide +kernel)

private theorem part20_240 : allLess 240 (one data 19) = true :=
  append_tests (m := 220) (n := 20) part20_220 (by decide +kernel)

private theorem part20_260 : allLess 260 (one data 19) = true :=
  append_tests (m := 240) (n := 20) part20_240 (by decide +kernel)

private theorem part20_280 : allLess 280 (one data 19) = true :=
  append_tests (m := 260) (n := 20) part20_260 (by decide +kernel)

private theorem part20_300 : allLess 300 (one data 19) = true :=
  append_tests (m := 280) (n := 20) part20_280 (by decide +kernel)

private theorem part20_320 : allLess 320 (one data 19) = true :=
  append_tests (m := 300) (n := 20) part20_300 (by decide +kernel)

private theorem part20_340 : allLess 340 (one data 19) = true :=
  append_tests (m := 320) (n := 20) part20_320 (by decide +kernel)

private theorem part20_352 : allLess 352 (one data 19) = true :=
  append_tests (m := 340) (n := 12) part20_340 (by decide +kernel)

theorem checked20 : Earlier data 20 := by
  apply Earlier.next checked19
  rw [row,Bool.and_eq_true]
  exact ⟨by decide +kernel,part20_352⟩

#print axioms checked20
end Bounds112.Finite
