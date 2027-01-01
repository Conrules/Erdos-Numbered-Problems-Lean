import ErdosGraph3.RamseyOrbitCheck

/-!
# The asymmetric step at input uniformity 8

The colour rule allows branch swaps at singleton splits.
The kernel checks the reduced lists on 10 and 11 leaves.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

set_option maxHeartbeats 64000000 in
theorem red8 : test false rule8 8 10 1 true = true := by decide +kernel

set_option maxHeartbeats 90000000 in
theorem blue8 : test false rule8 8 11 2 false = true := by decide +kernel

theorem step8 (x : 9 ≤ k) (y : 9 ≤ m) (g : Off (Fin n) 8 k m) :
    Off (Word n) 9 (k+1) (m+2) :=
  apply_tests (i := 9) stable8 (by decide) (by decide) red8 blue8 x y g

#print axioms red8
#print axioms blue8
#print axioms step8
end Bounds562.Step.Orbit
