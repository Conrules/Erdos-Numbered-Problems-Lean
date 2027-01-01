import ErdosGraph3.SplitTrialTarget

/-!
# Logarithmic bound from a single target

The numerical estimate for the full initial segment applies
unchanged to the weaker one-input-per-level condition.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early

variable {s i j n q C N t : ℕ}

theorem Target.real_bound (v : Config C s j n t) (z : Target v) :
    (Bounds562.R 3 n : ℝ) ≤ 3 * exp (2*v.plan.radius s) := by
  let A := v.plan.radius s
  have a : (n:ℝ) ≤ A := (Nat.cast_le.mpr v.big.2).trans (v.radius_bound s)
  have b : 1 ≤ A := v.plan.laws s le_rfl
  have h : 2 ≤ exp A := by linarith only [add_one_le_exp A,b]
  have l : (n:ℝ) ≤ 4 * exp A := by linarith only [a,h,add_one_le_exp A]
  have g := Nat.le_ceil (4 * exp A)
  have w := enough v z (Nat.cast_le.mp (l.trans g))
  refine (Nat.cast_le.mpr w).trans ?_
  have y := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*exp A)
  change (⌈4*exp A⌉₊ : ℝ) ≤ 3 * exp (2*A)
  rw [two_mul,exp_add]
  nlinarith only [y,h]

theorem Target.log_bound (v : Config C s j n t) (z : Target v) :
    Rado.L 3 n ≤ (s+1:ℝ)*(width C:ℝ)*log (depth C n t s)+3 := by
  have b := v.plan.laws s le_rfl
  have a := logUpper v.large (by linarith only [b]) (z.real_bound v)
  rw [log_mul (by norm_num) (by linarith only [b])] at a
  change Rado.L 3 n ≤ log 2 + log (radius C (depth C n t s) (s+1)) + 2 at a
  rw [radius_log,Nat.cast_succ] at a
  linarith only [a,log_two_le]

theorem fixed_bound (e : s ≤ j) (h : width C ≤ j)
    (z : Target (configure (s := s) h)) :
    Rado.L 3 (2^(j+s)) ≤ coeff C * (s+3:ℝ)^2 * 2^j := by
  have u := z.log_bound _
  have x := mul_le_mul_of_nonneg_left (depth_upper C e)
    (show 0 ≤ (s+1:ℝ)*(width C:ℝ) by positivity)
  have a : 1 ≤ (s+3:ℝ)^2 * 2^j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) s]))
      (one_le_pow₀ (by norm_num))
  unfold coeff
  linarith only [u,x,a,show 0 ≤ ((C:ℝ)+2)*(width C:ℝ)*(s+3)*2^j by positivity]


#print axioms Target.real_bound
#print axioms Target.log_bound
#print axioms fixed_bound
end Bounds562.Trial
