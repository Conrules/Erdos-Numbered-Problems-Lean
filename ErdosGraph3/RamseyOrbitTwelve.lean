import ErdosGraph3.RamseyOrbitCheck

/-!
# The asymmetric step at input uniformity 12

The colour rule allows arbitrary branch swaps.
The kernel checks the reduced lists on 14 and 15 leaves.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

def rule12 := table true 13 9
  0x80000000000000000000000000000800000000000000000000000000804000000000000000000000002004000000000000000000000000000080080000000000000000000010080500000000000000000000000280c0903a000000000000000000202c0c01828000000000000000000003e0006a0900000

set_option maxHeartbeats 64000000 in
theorem red12 : test true rule12 12 14 1 true = true := by decide +kernel

set_option maxHeartbeats 90000000 in
theorem blue12 : test true rule12 12 15 2 false = true := by decide +kernel

theorem step12 (x : 13 ≤ k) (y : 13 ≤ m) (g : Off (Fin n) 12 k m) :
    Off (Word n) 13 (k+1) (m+2) :=
  apply_tests (i := 13) (table_stable _ _ _ _) (by decide) (by decide) red12 blue12 x y g

#print axioms red12
#print axioms blue12
#print axioms step12
end Bounds562.Step.Orbit
