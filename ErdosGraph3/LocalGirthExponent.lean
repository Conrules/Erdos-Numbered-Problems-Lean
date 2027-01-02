import ErdosGraph3.LocalGirthExplicit
import ErdosGraph3.LocalDensityLimits

/-!
# The penultimate local-density exponent

For every p at least six, the penultimate exponent is at
least two thirds. The general lower bound approaches one
as p grows. This rules out the uniform half bound discussed
in the Formal Conjectures notes on problem 667.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

open Filter
open Bounds627.Scale (logs)
open scoped Topology
variable {k p m n : ℕ}

theorem eventually_power (p4 : 4 ≤ p) (l : 1 ≤ k) (u : 2*k ≤ p) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (1-1/(k:ℝ)) ≤ (H p ((p-1).choose 2) n:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ((p-2)^k),
    logs.eventually_ge_atTop ((1 + log p)*k)] with n i j f
  have a : Allow p k 1 := .inl ⟨rfl,u⟩
  have w := explicit a p4 l i (by simpa using j)
  rw [Nat.cast_one,Real.one_rpow,one_mul,log_one,sub_zero] at w
  have b : 0 < (k:ℝ) := Nat.cast_pos.mpr l
  have t : (1:ℝ) ≤ log n/k - log p := le_sub_iff_add_le.mpr ((le_div_iff₀ b).mpr f)
  exact (le_mul_of_one_le_right (by positivity) t).trans w

theorem exponent (p4 : 4 ≤ p) (l : 1 ≤ k) (u : 2*k ≤ p) :
    1 - 1/(k:ℝ) ≤ c p ((p-1).choose 2) := by
  apply lower_limit tendsto_const_nhds
  filter_upwards [eventually_power p4 l u,eventually_gt_atTop 1] with n w i
  have v : 1 < (n:ℝ) := by exact_mod_cast i
  have t := log_le_log (by positivity) w
  rw [log_rpow (by positivity)] at t
  exact (le_div_iff₀ (log_pos v)).mpr t

theorem penultimate (p4 : 4 ≤ p) :
    1 - 1/(↑(p/2:ℕ):ℝ) ≤ c p ((p-1).choose 2) :=
  exponent p4 (by omega) (by omega)

theorem two_thirds (p6 : 6 ≤ p) :
    2/3 ≤ c p ((p-1).choose 2) := by
  have t := exponent (p := p) (k := 3) (by omega) (by decide) (by omega)
  norm_num at t
  exact t

theorem counterexample (p6 : 6 ≤ p) :
    ¬ c p ((p-1).choose 2) ≤ 1/2 := by
  linarith only [two_thirds p6]

#print axioms eventually_power
#print axioms exponent
#print axioms penultimate
#print axioms two_thirds
#print axioms counterexample
end Bounds667.Growth
