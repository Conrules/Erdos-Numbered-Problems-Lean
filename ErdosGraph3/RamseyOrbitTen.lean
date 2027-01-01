import ErdosGraph3.RamseyOrbitCheck

/-!
# The asymmetric step at input uniformity 10

The colour rule allows branch swaps at singleton splits.
The kernel checks the reduced lists on 12 and 13 leaves.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

def rule10 := table false 11 7
  0x10200000000000000000000000000000000108100800000000000000408000000000009082020c0200000007001c0020a1c000000624a0038006830000

set_option maxHeartbeats 64000000 in
theorem red10 : test false rule10 10 12 1 true = true := by decide +kernel

set_option maxHeartbeats 90000000 in
theorem blue10 : test false rule10 10 13 2 false = true := by decide +kernel

theorem step10 (x : 11 ≤ k) (y : 11 ≤ m) (g : Off (Fin n) 10 k m) :
    Off (Word n) 11 (k+1) (m+2) :=
  apply_tests (i := 11) (table_stable _ _ _ _) (by decide) (by decide) red10 blue10 x y g

#print axioms red10
#print axioms blue10
#print axioms step10
end Bounds562.Step.Orbit
