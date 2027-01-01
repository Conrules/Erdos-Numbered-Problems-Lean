import ErdosGraph3.RamseyShapeCheck

/-!
# A pair of shape certificates for the six-to-seven step

Non-caterpillars on seven leaves use three statistics. Let x be
the size of the left child of the left subtree, zero for a leaf.
Let y be the number of leaves on the left at the first split with
at least two leaves on each side. Bit 6x+y of one of two masks
gives the colour, with the mask chosen by whether the gap is one.
The tests cover 429 ordered shapes on eight leaves and 1430 on nine.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

def leftMass : Shape → ℕ
  | tip => 0
  | join p _ => mass p

def secondLeft : Shape → ℕ
  | tip => 0
  | join p _ => leftMass p

def firstBranch : Shape → ℕ
  | tip => 0
  | join p q => if p = tip then firstBranch q else
    if q = tip then firstBranch p else mass p

def six (t : Shape) : Bool :=
  let mask : ℕ := if gap t = 1 then 9126824468 else 276873744
  mask.testBit (6*secondLeft t + firstBranch t)

set_option maxHeartbeats 3000000 in
theorem test_eight : check six 6 8 2 true = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem test_nine : check six 6 9 2 false = true := by decide +kernel

theorem red_six : Cert (by_shape six) 6 8 2 true :=
  certificate (by decide) test_eight

theorem blue_six : Cert (by_shape six) 6 9 2 false :=
  certificate (by decide) test_nine

#print axioms red_six
#print axioms blue_six
end Bounds562.Step
