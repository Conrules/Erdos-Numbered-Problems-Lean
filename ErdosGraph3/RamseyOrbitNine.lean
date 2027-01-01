import ErdosGraph3.RamseyOrbitCheck

/-!
# The asymmetric step at input uniformity 9

The colour rule allows arbitrary branch swaps.
The kernel checks the reduced lists on 11 and 12 leaves.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

def rule9 := table true 10 6
  0x200000000000000400000000000000200000000000810c000000000000612000000000c00524000

set_option maxHeartbeats 64000000 in
theorem red9 : test true rule9 9 11 1 true = true := by decide +kernel

set_option maxHeartbeats 90000000 in
theorem blue9 : test true rule9 9 12 2 false = true := by decide +kernel

theorem step9 (x : 10 ≤ k) (y : 10 ≤ m) (g : Off (Fin n) 9 k m) :
    Off (Word n) 10 (k+1) (m+2) :=
  apply_tests (i := 10) (table_stable _ _ _ _) (by decide) (by decide) red9 blue9 x y g

#print axioms red9
#print axioms blue9
#print axioms step9
end Bounds562.Step.Orbit
