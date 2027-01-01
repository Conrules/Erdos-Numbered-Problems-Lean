import ErdosGraph3.RamseyObstructionArms
import ErdosGraph3.RamseyFloorConstant

/-!
# A small certificate for the step from four to five

At arity five the parity of the size of the left child suffices on
non-caterpillars. Six leaves suffice to witness either violation.
This fills the transition below the uniform additive stepping rule.
-/

noncomputable section
namespace Bounds562.Step.Spine
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r i j : ℕ} {S : Finset (Word n)} {p q t u : Shape}
  {c : Finset (Fin n) → Bool} {b : Bool}

def four (t : Shape) : Bool := decide (leftMass t % 2 = 0)

theorem red : Cert (by_shape four) 4 6 2 true :=
  certificate (by decide) (by decide +kernel)

theorem blue : Cert (by_shape four) 4 6 2 false :=
  certificate (by decide) (by decide +kernel)

theorem four_step (x : 4 ≤ k) (y : 4 ≤ m) (h : Off (Fin n) 4 k m) :
    Off (Word n) 5 (k+2) (m+2) := by
  obtain ⟨d,i,j⟩ := h
  exact ⟨_,red.step (free _) (by decide) (by omega) i,
    blue.step (free _) (by decide) (by omega) j⟩

theorem additive (a : 4 ≤ r) (h : r+3 ≤ k) :
    2^(R r k - 1) < R (r+1) (k+2) := by
  by_cases p : 5 ≤ r
  · exact Low.diagonal_step p h
  obtain rfl : r = 4 := by omega
  have v := predecessor (by omega : 0 < k) (by omega : 0 < k) 4
  rw [diagonal] at v
  exact off_diag.mp (four_step (by omega) (by omega) v).power

#print axioms four_step
#print axioms additive
end Bounds562.Step.Spine
