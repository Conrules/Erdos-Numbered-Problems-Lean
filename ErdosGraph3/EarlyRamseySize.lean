import ErdosGraph3.EarlyRamseySchedule

/-!
# Cost of stopping after s rounds

At a fixed target the effect of the s rounds on the double
logarithm can be read off from one explicit expression. In
particular it does not grow with the number of unused levels.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {s i j n q C N t : ℕ} {L R D H : ℝ} {P : Plan s L}

theorem Config.real_bound (v : Config C s j n t) (z : Prefix C s j) :
    (Bounds562.R 3 n : ℝ) ≤ 3 * exp (2*v.plan.radius s) := by
  let A := v.plan.radius s
  have a : (n:ℝ) ≤ A := (Nat.cast_le.mpr v.big.2).trans (v.radius_bound s)
  have b : 1 ≤ A := v.plan.laws s le_rfl
  have h : 2 ≤ exp A := by linarith only [add_one_le_exp A,b]
  have l : (n:ℝ) ≤ 4 * exp A := by linarith only [a,h,add_one_le_exp A]
  have g := Nat.le_ceil (4 * exp A)
  have w := v.bounds z (Nat.cast_le.mp (l.trans g)) g
  refine (Nat.cast_le.mpr w).trans ?_
  have y := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*exp A)
  change (⌈4*exp A⌉₊ : ℝ) ≤ 3 * exp (2*A)
  rw [two_mul,exp_add]
  nlinarith only [y,h]

theorem Config.log_bound (v : Config C s j n t) (z : Prefix C s j) :
    Rado.L 3 n ≤ (s+1:ℝ)*(width C:ℝ)*log (depth C n t s)+3 := by
  have b := v.plan.laws s le_rfl
  have a := logUpper v.large (by linarith only [b]) (v.real_bound z)
  rw [log_mul (by norm_num) (by linarith only [b])] at a
  change Rado.L 3 n ≤ log 2 + log (radius C (depth C n t s) (s+1)) + 2 at a
  rw [radius_log,Nat.cast_succ] at a
  linarith only [a,log_two_le]

#print axioms Config.real_bound
#print axioms Config.log_bound
end Bounds562.Early
