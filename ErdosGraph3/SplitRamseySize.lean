import ErdosGraph3.SplitRamseyTargets

/-!
# Conditional finite upper bound on the triple Ramsey number

The ceiling is used only once at the root of the refinement.
The estimate applies unchanged to every smaller target of size
at least two. This avoids assuming regularity of the Ramsey
numbers between the tested dyadic scales.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {i j p n q t C : ℕ} {D H R : ℝ}

theorem Ready.bound (u : Ready C p n t) (z : Splitting C) :
    (Bounds562.R 3 n : ℝ) ≤ 3 * exp (radius C (depth C n t p) p) := by
  let A := radius C (depth C n t p) p
  have a : (n:ℝ) ≤ A := u.large
  have b : 0 ≤ A := (Nat.cast_nonneg _).trans a
  have j : 1 ≤ exp A := one_le_exp b
  have l : (n:ℝ) ≤ 2 * exp A := by linarith only [a,j,add_one_le_exp A]
  have g := Nat.le_ceil (2 * exp A)
  have w := u.schedule.forces z u.npos (Nat.cast_le.mp (l.trans g)) g
  refine (Nat.cast_le.mpr w).trans ?_
  have v := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*exp A)
  change (⌈2 * exp A⌉₊ : ℝ) ≤ 3 * exp A
  linarith only [v,j]

theorem logUpper {k : ℕ} (v : 1 < k) (a : 1 ≤ R) (h : (Bounds562.R 3 k:ℝ) ≤ 3*exp R) :
    Rado.L 3 k ≤ log R + 2 := by
  have x : 0 < Bounds562.R 3 k := (show 0 < k by omega).trans_le (size_le 3 k)
  have b := log_le_log (by positivity) h
  rw [log_mul (by norm_num) (by positivity),log_exp] at b
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have j : log (Bounds562.R 3 k) ≤ R*3 := by linarith only [e,b,a]
  have y := log_le_log (Rado.positive 3 v) j
  rw [log_mul (by linarith only [a]) (by norm_num)] at y
  exact y.trans (add_le_add le_rfl (by linarith only [e]))

theorem Ready.log_bound (u : Ready C p n t) (z : Splitting C) {k : ℕ}
    (v : 1 < k) (x : k ≤ n) :
    Rado.L 3 k ≤ p*(width C:ℝ)*log (depth C n t p)+2 := by
  have a : 1 ≤ depth C n t p := by linarith only [u.big]
  have j := logUpper v (radius_one C p a)
    ((Nat.cast_le.mpr (target_mono x)).trans (u.bound z))
  rwa [radius_log] at j

#print axioms Ready.bound
#print axioms logUpper
#print axioms Ready.log_bound
end Bounds562.Split
