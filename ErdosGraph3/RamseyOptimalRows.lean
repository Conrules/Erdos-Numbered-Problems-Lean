import ErdosGraph3.RamseyOptimalChecklist

/-!
# Verifying the finite certificate

Each proof evaluates a full row with kernel reduction.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {l : ℕ}

set_option maxHeartbeats 16000000 in
theorem row0 : row 0 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem row1 : row 1 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem row2 : row 2 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem row3 : row 3 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem row4 : row 4 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem row5 : row 5 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem row6 : row 6 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem row7 : row 7 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem row8 : row 8 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem row9 : row 9 = true := by decide +kernel

theorem rows (h : l < 10) : row l := by
  rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9

#print axioms rows
end Bounds562.Step.Optimal
