import ErdosGraph3.ForcingGrowthPower

/-!
# The order estimates through seven vertices in Erdős 766

For every k≤7 and k<l≤⌊k²/4⌋ the exponent is 3/2 up to
2(k−2) edges and 5/3 above that. The same proof covers two
ranges of larger parameters. The statements are about orders
of growth and do not assert convergence of leading coefficients.
-/

noncomputable section
namespace Bounds766.Growth
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open scoped Classical

open Filter Asymptotics
variable {k l : ℕ}

/-- Both the source version and the fixed-pattern version. -/
def Both (k l : ℕ) (r : ℝ) : Prop :=
  ((fun n : ℕ => (forcingNumber n k l:ℝ)) =Θ[atTop] (fun n : ℕ => (n:ℝ)^r)) ∧
  ((fun n : ℕ => (fixed n k l:ℝ)) =Θ[atTop] (fun n : ℕ => (n:ℝ)^r))

theorem erdos_766_pair (hk : 4 ≤ k)
    (dense : k^2+2*k < 8*l) (fit : l ≤ 2*(k-2)) : Both k l (3/2) := by
  have h := sandwich (a := fun n => forcingNumber n k l) (b := fun n => fixed n k l)
    (C := 32768) (D := k-3) (u := 3) (v := 2) (by decide)
    (by filter_upwards [eventually_ge_atTop 8] with n hn
        exact erdos_766_pair_finite hn hk dense fit)
  unfold Both
  norm_num at h ⊢
  exact h

theorem erdos_766_triple (hk : 6 ≤ k)
    (dense : k^2+2*k < 6*l) (fit : l ≤ 3*(k-3)) : Both k l (5/3) := by
  have h := sandwich (a := fun n => forcingNumber n k l) (b := fun n => fixed n k l)
    (C := 2476099) (D := max 8 (k-4)) (u := 5) (v := 3) (by decide)
    (by filter_upwards [eventually_ge_atTop (16*100^3)] with n hn
        exact erdos_766_triple_finite hn hk dense fit)
  unfold Both
  norm_num at h ⊢
  exact h

theorem erdos_766_through_seven (hk : k ≤ 7) (low : k < l) (high : l ≤ k^2/4) :
    Both k l (if l ≤ 2*(k-2) then 3/2 else 5/3) := by
  split
  · apply erdos_766_pair <;> interval_cases k <;> omega
  apply erdos_766_triple <;> interval_cases k <;> omega

theorem eleven_twenty_four : Both 11 24 (5/3) :=
  erdos_766_triple (by decide) (by decide) (by decide)

#print axioms erdos_766_pair
#print axioms erdos_766_triple
#print axioms erdos_766_through_seven
#print axioms eleven_twenty_four
end Bounds766.Growth
