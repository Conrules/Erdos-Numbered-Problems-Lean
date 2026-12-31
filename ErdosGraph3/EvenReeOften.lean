import ErdosGraph3.EvenReeExpand
import ErdosGraph3.EvenPolarityOften

/-!
# Subsequence Ramsey lower bounds for eight and ten

The q⁴ main colours from the twisted cubic geometry incur
an additional cost of o(q⁴) colours within the parts. For
each length separately this gives coefficient arbitrarily
close to one along a sequence of colour counts.
-/

noncomputable section
namespace Bounds555.Ree
open Function Bounds572 Bounds572.Twist
open scoped Classical

open Filter Real

theorem often {d : ℕ} [NeZero d] (z : 2 ≤ d) (u : d ≤ 5) {c : ℝ} (w : c < 1) :
    ∃ᶠ k : ℕ in atTop, c*(k:ℝ)^((5:ℝ)/4) < (ramsey d k:ℝ) := by
  rw [show (5:ℝ)/4 = (power 4)⁻¹ by norm_num [power]]
  exact (large_family z u).subsequence z (by decide)
    (odd_powers (by decide : 2 ≤ 3) (expand z u)) w

theorem eight_often {c : ℝ} (w : c < 1) :
    ∃ᶠ k : ℕ in atTop, c*(k:ℝ)^((5:ℝ)/4) < (ramsey 4 k:ℝ) :=
  often (by decide) (by decide) w

theorem ten_often {c : ℝ} (w : c < 1) :
    ∃ᶠ k : ℕ in atTop, c*(k:ℝ)^((5:ℝ)/4) < (ramsey 5 k:ℝ) :=
  often (by decide) (by decide) w
#print axioms often
#print axioms eight_often
#print axioms ten_often
end Bounds555.Ree
