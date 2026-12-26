import ErdosGraph3.SchutteUniform

/-!
# Explicit uniform bounds for Schütte's tournament function

These are finite, integer versions of the chain estimate. The asymptotic
comparison is with Mukunda (2026), Theorem 1.3. No analytic estimate
or externally computed real number is used in any proof.
-/

namespace Bounds902
set_option maxRecDepth 150000
set_option maxHeartbeats 4000000

private def coeffsthree_fifths : List ℕ :=
  [474999999, 990624998]

theorem uniform_three_fifths {n : ℕ} (hn : 140 ≤ n) :
    3 * n * 2^n ≤ 5 * f n := by
  exact Uniform.bound (M := 1) (d := 100000000) (c := 14) (q := 5)
    (t0 := 70) (xs := coeffsthree_fifths) (by decide +kernel) (by decide +kernel) hn
#print axioms uniform_three_fifths

private def coeffstwo_thirds : List ℕ :=
  [995801506, 2141729362, 4362948646]

theorem uniform_two_thirds {n : ℕ} (hn : 384 ≤ n) :
    2 * n * 2^n ≤ 3 * f n := by
  exact Uniform.bound (M := 2) (d := 100000000) (c := 16) (q := 6)
    (t0 := 96) (xs := coeffstwo_thirds) (by decide +kernel) (by decide +kernel) hn
#print axioms uniform_two_thirds

private def coeffsseven_tenths : List ℕ :=
  [1005390242, 2185169108, 4501621465, 9056131446]

theorem uniform_seven_tenths {n : ℕ} (hn : 812 ≤ n) :
    7 * n * 2^n ≤ 10 * f n := by
  exact Uniform.bound (M := 2) (d := 100000000) (c := 29) (q := 7)
    (t0 := 203) (xs := coeffsseven_tenths) (by decide +kernel) (by decide +kernel) hn
#print axioms uniform_seven_tenths

private def coeffsthree_quarters : List ℕ :=
  [2041622011, 4489201367, 9359380154, 19065629920, 38416804059, 76999980059]

theorem uniform_three_quarters {n : ℕ} (hn : 6480 ≤ n) :
    3 * n * 2^n ≤ 4 * f n := by
  exact Uniform.bound (M := 4) (d := 100000000) (c := 81) (q := 10)
    (t0 := 810) (xs := coeffsthree_quarters) (by decide +kernel) (by decide +kernel) hn
#print axioms uniform_three_quarters

private def coeffsnineteen_25 : List ℕ :=
  [3069470479, 6759875972, 14115997119, 28803286166, 58138364920, 116734419483, 
    233780820897, 467583706729]

theorem uniform_nineteen_25 {n : ℕ} (hn : 17688 ≤ n) :
    19 * n * 2^n ≤ 25 * f n := by
  exact Uniform.bound (M := 6) (d := 100000000) (c := 134) (q := 11)
    (t0 := 1474) (xs := coeffsnineteen_25) (by decide +kernel) (by decide +kernel) hn
#print axioms uniform_nineteen_25

private def coeffs769 : List ℕ :=
  [12297565354, 27111044004, 56673141275, 115767543102, 233939119110, 470267439514, 
    942903875289, 1888140982247, 3778545970942, 7559218648508, 15120289985487, 
    30241884928453, 60483979534732]

theorem uniform_769 {n : ℕ} (hn : 883200 ≤ n) :
    769 * n * 2^n ≤ 1000 * f n := by
  exact Uniform.bound (M := 24) (d := 100000000) (c := 1150) (q := 16)
    (t0 := 18400) (xs := coeffs769) (by decide +kernel) (by decide +kernel) hn
#print axioms uniform_769

end Bounds902
