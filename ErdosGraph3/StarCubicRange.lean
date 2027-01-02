import ErdosGraph3.StarCubicTest
import Mathlib.Tactic.IntervalCases

/-!
# Exact polynomial checks for 6 through 26

Square two positive comparisons to check the integer
endpoints using rational arithmetic. No search over graphs
is involved.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

def low (m : ℝ) := mainTerm m (2*((m+1)*m+1+3)) (14*((m+1)*m+1+3))
def high (m : ℝ) := mainTerm m 0 0
def slack (m : ℝ) := 216*((m+1)*m+1+3+3)

set_option maxHeartbeats 3000000 in
theorem polynomials {n : ℕ} (i : 6 ≤ n) (j : n ≤ 26) :
    0 < low n ∧ (16*(n:ℝ)^4+slack n)^2 < low n ^ 2 * n ∧
    high n ^ 2 * n < (48*(n:ℝ)^4-slack n)^2 ∧ 0 < 48*(n:ℝ)^4-slack n := by
  interval_cases n <;> norm_num [low,high,slack,mainTerm]

theorem validate {n : ℕ} {t : ℝ} (i : 6 ≤ n) (j : n ≤ 26)
    (u : 0 ≤ t) (v : t^2 = (n:ℝ)) :
    16*(n:ℝ)^4 + slack n < low n*t ∧ high n*t < 48*(n:ℝ)^4 - slack n := by
  obtain ⟨a,b,c,d⟩ := polynomials i j
  have p : (low n*t)^2 = low n ^ 2 * n := by rw [mul_pow,v]
  have q : (high n*t)^2 = high n ^ 2 * n := by rw [mul_pow,v]
  rw [← p] at b
  rw [← q] at c
  constructor
  · by_contra! e
    exact b.not_ge (pow_le_pow_left₀ (mul_nonneg a.le u) e _)
  by_contra! e
  exact c.not_ge (pow_le_pow_left₀ d.le e _)
#print axioms polynomials
#print axioms validate
end Bounds552.Cubic
