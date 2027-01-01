import ErdosGraph3.RamseyOrbitEight
import ErdosGraph3.RamseyOrbitNine
import ErdosGraph3.RamseyOrbitTen
import ErdosGraph3.RamseyOrbitTwelve

/-!
# Exact common floor for every uniformity at least seven

The four remaining finite tests complete the range starting
at seven. This gives the minimal floor in Question 4 of
Section 9 of arXiv:2612.00040 throughout that range. The upper
construction works for any pair of sizes at or above the floor.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

theorem transfer (h : 7 ≤ r) (x : r+1 ≤ k) (y : r+1 ≤ m)
    (g : Off (Fin n) r k m) : Off (Word n) (r+1) (k+1) (m+2) := by
  by_cases e : Optimal.Range r
  · exact Optimal.transfer e x y g
  unfold Optimal.Range at e
  rcases (show r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 12 by omega) with rfl|rfl|rfl|rfl
  · exact step8 x y g
  · exact step9 x y g
  · exact step10 x y g
  exact step12 x y g

theorem sharp (h : 7 ≤ r) : Threshold r m ↔ r+1 ≤ m := by
  refine ⟨necessary (by omega),?_⟩
  intro q k a n
  exact transfer h (q.trans a) (q.trans a)

theorem bound (h : 7 ≤ r) (x : r+1 ≤ k) (y : r+1 ≤ m) :
    2^(Ramsey r k m - 1) < Ramsey (r+1) (k+1) (m+2) :=
  threshold.mp (transfer h x y (predecessor (by omega) (by omega) r)).power

theorem diagonal_bound (h : 7 ≤ r) (x : r+1 ≤ k) :
    2^(R r k - 1) < R (r+1) (k+2) := by
  have g := predecessor (by omega : 0 < k) (by omega : 0 < k) r
  have v := (transfer h x x g).weaken (by omega : k+1 ≤ k+2) le_rfl
  rw [diagonal] at v
  exact off_diag.mp v.power

#print axioms transfer
#print axioms sharp
#print axioms bound
#print axioms diagonal_bound
end Bounds562.Step.Orbit
