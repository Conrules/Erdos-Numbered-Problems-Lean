import ErdosGraph3.EvenSplitRatio

/-!
# From a palette coefficient to a Ramsey coefficient

For n below c k^(1/α), a budget of c^(−α)n^α fits into k
colours. Here α is the palette exponent.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

open Filter Real
open scoped Topology
variable {a b c x y : ℝ}

lemma allowance (u : 0 < m) (v : 0 < c) (w : c < weight m) :
    expense m < (c^(power m))⁻¹ := by
  have q := power_pos u
  have a := Real.rpow_lt_rpow v.le w q
  rw [weight,← Real.rpow_mul (gap_pos u).le,inv_mul_cancel₀ q.ne',Real.rpow_one] at a
  exact (inv_lt_inv₀ (gap_pos u) (by positivity)).mpr a

lemma available (u : 0 < m) (v : 0 < c) {n k r : ℕ}
    (i : (n:ℝ) ≤ c*(k:ℝ)^((power m)⁻¹))
    (j : (r:ℝ) ≤ (c^(power m))⁻¹*(n:ℝ)^(power m)) : r ≤ k := by
  have q := power_pos u
  have g := Real.rpow_le_rpow (by positivity) i q.le
  rw [Real.mul_rpow v.le (by positivity),← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ q.ne',Real.rpow_one] at g
  have l := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (c^(power m))⁻¹)
  rw [inv_mul_cancel_left₀ (by positivity)] at l
  exact_mod_cast j.trans l

#print axioms allowance
#print axioms available
end Bounds555
