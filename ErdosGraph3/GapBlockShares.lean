import ErdosGraph3.GapBlockThree

/-!
# Lower densities for large additive jumps

The three-step result yields lower density at least 1/3
for indices exceeding any fixed positive multiple of j².
For every smaller positive exponent we obtain at least 1/2.
The count losses are bounded independently of n.
-/

noncomputable section
namespace RamseyGaps.Blocks
open Finset Filter Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {k l m n s t d : ℕ} {x y : ℝ}

theorem one_third (t : 0 < y) :
    ∃ M : ℕ, ∀ n : ℕ, n ≤ 3 * #((range n).filter fun j : ℕ =>
      y * (j:ℝ)^2 < (diag (j+1):ℝ) - diag j) + M := by
  obtain ⟨m,h⟩ := eventually_atTop.1 (three t)
  refine ⟨m+2,fun n => ?_⟩
  rcases le_or_gt m n with a|a
  · have e := count_hits (n := n) (d := 3)
      (D := fun j => y * (j:ℝ)^2 < (diag (j+1):ℝ) - diag j) h a
    omega
  omega

theorem one_half (p : 0 ≤ x) (q : x < 2) (t : 0 < y) :
    ∃ M : ℕ, ∀ n : ℕ, n ≤ 2 * #((range n).filter fun j : ℕ =>
      y * (j:ℝ)^x < (diag (j+1):ℝ) - diag j) + M := by
  obtain ⟨m,h⟩ := eventually_atTop.1 (two p q t)
  refine ⟨m+1,fun n => ?_⟩
  rcases le_or_gt m n with a|a
  · have e := count_hits (n := n) (d := 2)
      (D := fun j => y * (j:ℝ)^x < (diag (j+1):ℝ) - diag j) h a
    omega
  omega
#print axioms one_third
#print axioms one_half
end RamseyGaps.Blocks
