import ErdosGraph3.RamseyFloorNecessary
import ErdosGraph3.RamseyShiftSeven
import ErdosGraph3.RamseyShiftSmall

/-!
# A uniform additive threshold of three for the (+1,+2) step

For every input uniformity r ≥ 5, both targets may be taken at
least r+3. In particular this answers the last question of
Section 9, item 4 of C. Lysenstøen, arXiv:2612.00040. At r = 7
the common threshold is exactly eight. This is an additive
stepping-up result relevant to Erdős 562, whose general lower
bound remains separate.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {c : Finset (Fin n) → Bool}

theorem uniform_step (h : 5 ≤ r) (x : r+3 ≤ k) (y : r+3 ≤ m)
    (g : Off (Fin n) r k m) : Off (Word n) (r+1) (k+1) (m+2) := by
  by_cases l : 8 ≤ r
  · exact big_step l (by omega) (by omega) (.inl y) g
  rcases (show r = 5 ∨ r = 6 ∨ r = 7 by omega) with rfl|rfl|rfl
  · exact transfer5 (by omega) (by omega) g
  · exact transfer6 (by omega) (by omega) g
  exact transfer7 (by omega) (by omega) g

theorem uniform_bound (h : 5 ≤ r) (x : r+3 ≤ k) (y : r+3 ≤ m) :
    2^(Ramsey r k m - 1) < Ramsey (r+1) (k+1) (m+2) := by
  have w := predecessor (by omega : 0 < k) (by omega : 0 < m) r
  exact threshold.mp (uniform_step h x y w).power

theorem constant : ∀ r ≥ 5, Threshold r (r+3) :=
  fun _ h _ x _ => uniform_step h x x

theorem exact_seven : Threshold 7 m ↔ 8 ≤ m := by
  refine ⟨fun h => necessary (by decide) h,?_⟩
  intro h k x n
  exact transfer7 (by omega) (by omega)

theorem odd (h : 7 ≤ r) (j : r%2 = 1) : Threshold r (r+2) := by
  intro k x n g
  by_cases w : r = 7
  · subst r
    exact transfer7 (by omega) (by omega) g
  exact big_step (by omega) x x (.inr j) g

theorem diagonal_step (h : 5 ≤ r) (x : r+3 ≤ k) :
    2^(R r k - 1) < R (r+1) (k+2) := by
  have p := predecessor (by omega : 0 < k) (by omega : 0 < k) r
  have g := ((uniform_step h x x p).weaken (by omega : k+1 ≤ k+2) le_rfl).power
  rw [diagonal] at g
  exact off_diag.mp g

#print axioms uniform_step
#print axioms uniform_bound
#print axioms constant
#print axioms exact_seven
#print axioms odd
#print axioms diagonal_step
end Bounds562.Step.Low
