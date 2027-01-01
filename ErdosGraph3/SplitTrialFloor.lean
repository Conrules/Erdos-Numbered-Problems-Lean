import ErdosGraph3.SplitTrialAudit

/-!
# A lower bound for the order of each prescribed test

The parameter covering the terminal obstruction already
dominates 2^(2^j). Thus a single example at the prescribed
order gives a double-exponential lower bound at that target,
with a slope depending only on the prefix length.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early
variable {s i j k n q C N t : ℕ}

lemma scale_floor (j s : ℕ) : 2^(2^j) ≤ Early.scale j s ^ 10 := by
  have a : 2^j ≤ (s+3)*2^j := Nat.le_mul_of_pos_left _ (by omega)
  have b : 2^(2^j) ≤ Early.scale j s :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) a).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  exact b.trans (by simpa using Nat.pow_le_pow_right (scale_pos j s) (by decide : 1 ≤ 10))

theorem size_floor (h : width C ≤ j) (s : ℕ) :
    (2:ℝ)^(2:ℝ)^((2:ℝ)^j) ≤ size (configure (s := s) h) := by
  let v := configure (s := s) h
  have a : (2:ℝ)^((2:ℝ)^j) ≤ v.plan.radius s := by
    apply le_trans _ (v.radius_bound s)
    have b := (Nat.cast_le (α := ℝ)).mpr (scale_floor j s)
    push_cast at b
    rw [show (2:ℝ)^j = ((2^j:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast]
    simpa only [Nat.cast_pow] using b
  apply le_trans _ (Nat.le_ceil (4*exp (v.plan.radius s)))
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans (exp_le_exp.mpr ?_) (show exp (v.plan.radius s) ≤ 4*exp (v.plan.radius s)
    by linarith only [exp_pos (v.plan.radius s)])
  exact (mul_le_of_le_one_left (by positivity) log_two_le).trans a

lemma scale_lower (h : width C ≤ j) (w : ExampleAt (configure (s := s) h)) :
    (2:ℝ)^(2:ℝ)^((2:ℝ)^j) < Bounds562.R 3 (2^(j+s)) :=
  (size_floor h s).trans_lt (Nat.cast_lt.mpr ((example_iff _).mp w))

#print axioms scale_floor
#print axioms size_floor
#print axioms scale_lower
end Bounds562.Trial
