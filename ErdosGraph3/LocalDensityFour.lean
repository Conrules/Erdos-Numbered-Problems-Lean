import ErdosGraph3.LocalDensityJumps
import Mathlib.Tactic.IntervalCases

/-!
# The remaining comparison at four vertices

The assertion for three vertices follows. At four vertices,
the entire assertion is equivalent to c(4,3) > 1/2.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

open Bounds627.Scale (logs loglog)
open scoped Topology
variable {n p q r m k : ℕ} {u v A₀ ε : ℝ} {f : ℕ → ℝ}

theorem three : Strict 3 := by
  intro x hx y hy g
  change 1 ≤ x ∧ x ≤ 2 at hx
  change 1 ≤ y ∧ y ≤ 2 at hy
  obtain rfl : x = 1 := by omega
  obtain rfl : y = 2 := by omega
  exact jump_last (p := 1) le_rfl

theorem four_bounds :
    c 4 1 < c 4 2 ∧ c 4 2 = 1/2 ∧ 1/2 ≤ c 4 3 ∧ c 4 3 ≤ 2/3 ∧
      c 4 3 < c 4 4 ∧ c 4 4 = 1 := by
  refine ⟨jump_mid (p := 2) le_rfl,exact_mid (p := 2) (by decide),
    square_root (p := 2) (r := 3) (by decide) (by decide),?_,
    jump_last (p := 2) (by decide),endpoint 2⟩
  refine (upper (p := 4) (r := 3) (by decide) (by decide) (by decide)).trans ?_
  norm_num

theorem four_iff : Strict 4 ↔ 1/2 < c 4 3 := by
  obtain ⟨a,b,_,_,d,_⟩ := four_bounds
  rw [← b]
  constructor
  · exact fun t => t (show 2 ∈ Set.Icc (1:ℕ) 4 from ⟨by decide,by decide⟩)
      (show 3 ∈ Set.Icc (1:ℕ) 4 from ⟨by decide,by decide⟩) (by decide)
  intro i x hx y hy g
  change 1 ≤ x ∧ x ≤ 4 at hx
  change 1 ≤ y ∧ y ≤ 4 at hy
  have lx := hx.1
  have uy := hy.2
  have ux : x ≤ 3 := by omega
  have ly : 2 ≤ y := by omega
  interval_cases x <;> interval_cases y <;>
    first | omega | exact a | exact i | exact d | exact a.trans i | exact i.trans d |
      exact (a.trans i).trans d
#print axioms three
#print axioms four_bounds
#print axioms four_iff
end Bounds667
