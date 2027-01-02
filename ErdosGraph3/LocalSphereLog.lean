import ErdosGraph3.LocalSpherePolynomial

/-!
# Exponent from the distance-layer inequality

Letting the order tend to infinity removes the fixed factor
from the polynomial bound.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

open Filter
open Bounds627.Scale (logs)
open scoped Topology

theorem log_form (a : Fit p r k h) (e : r+q = p.choose 2) (l : 1 < n) :
    (h:ℝ)/(h+1) - (log (factor p k h)/(h+1))/log n ≤ ratio p q n := by
  have g : 1 < (n:ℝ) := by exact_mod_cast l
  have b := log_pos g
  have t : 0 < (H p q n:ℝ) := by exact_mod_cast H_pos l.le
  have j : 0 < (factor p k h:ℝ) := Nat.cast_pos.mpr a.factor_pos
  have w : (n:ℝ)^h ≤ factor p k h * (H p q n:ℝ)^(h+1) := by
    exact_mod_cast polynomial a e l.le
  have u := log_le_log (by positivity) w
  rw [log_mul j.ne' (by positivity),log_pow,log_pow] at u
  push_cast at u
  rw [ratio,le_div_iff₀ b,sub_mul,div_mul_cancel₀ _ b.ne',div_mul_eq_mul_div,
    ← sub_div,div_le_iff₀ (by positivity)]
  linarith only [u]

theorem exponent (a : Fit p r k h) (e : r+q = p.choose 2) :
    (h:ℝ)/(h+1) ≤ c p q := by
  have v : Tendsto (fun n : ℕ =>
      (h:ℝ)/(h+1) - (log (factor p k h)/(h+1))/log n)
      atTop (𝓝 ((h:ℝ)/(h+1))) := by
    simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero,sub_zero] using
      ((logs.inv_tendsto_atTop.const_mul (log (factor p k h)/((h:ℝ)+1))).const_sub
        ((h:ℝ)/(h+1)))
  exact lower_limit v ((eventually_gt_atTop 1).mono fun _ i => log_form a e i)

#print axioms log_form
#print axioms exponent
end Bounds667.Sphere
