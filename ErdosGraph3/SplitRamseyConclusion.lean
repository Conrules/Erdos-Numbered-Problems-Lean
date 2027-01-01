import ErdosGraph3.SplitRamseyCubic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Implications of the splitting hypothesis in every fixed uniformity

The proposed triple bound would give a subpower upper bound on
the iterated logarithm for every fixed uniformity at least three.
The assertion Splitting C, stated explicitly in SplitRamseyHypothesis,
is an unresolved input. There is no unconditional negative answer here.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

open Filter Asymptotics Rado

variable {C r : ℕ} {a : ℝ}

theorem compare (h : 3 ≤ r) : L r =O[atTop] L 3 := by
  apply IsBigO.of_bound 2
  filter_upwards [transfer h zero_lt_one,(L_top r).eventually (eventually_ge_atTop 0),
    (L_top 3).eventually (eventually_ge_atTop (log 3+1))] with k i j l
  have v : 0 ≤ L 3 k := (by have := log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
                            linarith : 0 ≤ log 3+1).trans l
  rw [Real.norm_of_nonneg j,Real.norm_of_nonneg v]
  linarith only [i,l]

theorem polylog (z : Splitting C) (h : 3 ≤ r) :
    L r =O[atTop] (fun k : ℕ => (log k)^3) := by
  refine (compare h).trans ?_
  apply IsBigO.of_bound (K C / (log 2)^3)
  filter_upwards [eventually_ge_atTop (2^(width C)),(L_top 3).eventually (eventually_ge_atTop 0),
    eventually_ge_atTop (1:ℕ)] with k x y k₀
  have l : 0 ≤ log k := log_nonneg (by exact_mod_cast k₀)
  rw [Real.norm_of_nonneg y,Real.norm_of_nonneg (by positivity)]
  exact cubic z x

theorem subpower (z : Splitting C) (h : 3 ≤ r) (x : 0 < a) :
    (fun k => log^[r-1] (Bounds562.R r k)) =o[atTop] (fun k : ℕ => (k:ℝ)^a) := by
  refine (polylog z h).trans_isLittleO ?_
  have p := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) x).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def,Real.rpow_natCast] using p

theorem negative_each (z : Splitting C) (h : 3 ≤ r) :
    ¬ ((fun k => log^[r-1] (Bounds562.R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) := by
  have a : L r =o[atTop] (fun k : ℕ => (k:ℝ)) := by
    have y := subpower z h zero_lt_one
    simp only [Real.rpow_one] at y
    exact y
  have t : ∃ᶠ k in atTop, L r k ≠ 0 :=
    ((L_top r).eventually (eventually_gt_atTop 0)).frequently.mono fun _ i => i.ne'
  exact fun u => a.not_isBigO t u.2

theorem negative_564 (z : Splitting C) :
    ¬ (∃ c > (0:ℝ), ∀ᶠ k : ℕ in atTop, (2:ℝ)^(2:ℝ)^(c*k) ≤ Bounds562.R 3 k) :=
  fun v => negative_each z le_rfl ((fixed_iff le_rfl).mpr v)

theorem negative_562 (z : Splitting C) :
    ¬ (∀ r ≥ 3, (fun k => log^[r-1] (Bounds562.R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) :=
  fun v => negative_564 z (all_iff.mp v)

#print axioms compare
#print axioms polylog
#print axioms subpower
#print axioms negative_each
#print axioms negative_564
#print axioms negative_562
end Bounds562.Split
