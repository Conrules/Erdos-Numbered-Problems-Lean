import ErdosGraph3.BicliqueLowerInteger
import Mathlib.Tactic.IntervalCases

/-!
# The short initial range

All inequalities here use the kernel's natural-number arithmetic.
-/

noncomputable section
namespace Bounds560.Lower
open Finset SimpleGraph Filter Real Bounds560.Local
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {x y : V}
  {k m n : ℕ} {a b c r t u z : ℝ}

theorem small (p : 6 ≤ n) (q : n ≤ 13) :
    (1/11:ℝ) * (n:ℝ)^2 * 2^n < size n := by
  have f : 2*n^2*2^n < 11*(2*size n) := by
    interval_cases n
    · have h := integer (n := 6) (l := 347) (d := 37) (by decide) (by decide) (by decide)
      omega
    · have h := integer (n := 7) (l := 1015) (d := 63) (by decide) (by decide) (by decide)
      omega
    · have h := integer (n := 8) (l := 2799) (d := 105) (by decide) (by decide) (by decide)
      omega
    · have h := integer (n := 9) (l := 7392) (d := 171) (by decide) (by decide) (by decide)
      omega
    · have h := integer (n := 10) (l := 18894) (d := 274) (by decide) (by decide) (by decide)
      omega
    · have h := integer (n := 11) (l := 47053) (d := 433) (by decide) (by decide) (by decide)
      omega
    · have h := integer (n := 12) (l := 114739) (d := 677) (by decide) (by decide) (by decide)
      omega
    · have h := integer (n := 13) (l := 274969) (d := 1048) (by decide) (by decide) (by decide)
      omega
  have k : 2*(n:ℝ)^2*2^n < 11*(2*(size n:ℝ)) := by exact_mod_cast f
  linarith only [k]

theorem six : 212 ≤ size 6 := by
  have h := integer (n := 6) (l := 347) (d := 37) (by decide) (by decide) (by decide)
  omega
#print axioms small
#print axioms six
end Bounds560.Lower
