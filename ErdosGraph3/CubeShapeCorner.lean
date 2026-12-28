import ErdosGraph3.CubeShapeLines
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A corner in the limiting square supersaturation profile

For any fixed p in [0,1], consider the minimum proportion of
filled coordinate squares among subgraphs retaining at least
p of all edges. This minimum converges. The limiting function
is not differentiable at p = 3/4. It is 3p²−2p on [3/4,1]
and has supporting lines of all slopes from 11/6 to 5/2 at
3/4. This leaves the square-free threshold in
https://www.erdosproblems.com/86 open.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Shape Filter

theorem erdos_86_profile (p η : ℝ) (hp : p ≤ 1) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (∀ H : Graph n, H ≤ cube n → p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (profile p-η)*squareCount (cube n) ≤ (squareCount H : ℝ)) ∧
      (∃ H : Graph n, H ≤ cube n ∧ p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
        (squareCount H : ℝ) ≤ (profile p+η)*squareCount (cube n)) :=
  Shape.limit hp e

theorem erdos_86_profile_high (p : ℝ) (h : 3/4 ≤ p) (hp : p ≤ 1) :
    profile p = 3*p^2 - 2*p := high h hp

theorem Shape.forced_slope {s : ℝ} (hs : 11/6 ≤ s) (fs : s ≤ 5/2)
    (h : DifferentiableAt ℝ profile (3/4)) : deriv profile (3/4) = s := by
  have t : IsLocalMin (fun p => profile p - s*p) (3/4) := by
    filter_upwards [gt_mem_nhds (by norm_num : (3:ℝ)/4 < 1)] with p hp
    exact show profile (3/4) - s*(3/4) ≤ profile p - s*p by
      linarith only [supporting hs fs (le_of_lt hp)]
  have v := t.hasDerivAt_eq_zero (h.hasDerivAt.sub ((hasDerivAt_id' _).const_mul s))
  linarith only [v]

theorem erdos_86_nondifferentiable : ¬ DifferentiableAt ℝ profile (3/4) := by
  intro h
  have u := forced_slope (s := 11/6) le_rfl (by norm_num) h
  have v := forced_slope (s := 5/2) (by norm_num) le_rfl h
  linarith only [u,v]

#print axioms erdos_86_profile
#print axioms erdos_86_profile_high
#print axioms Shape.forced_slope
#print axioms erdos_86_nondifferentiable
end Bounds86
