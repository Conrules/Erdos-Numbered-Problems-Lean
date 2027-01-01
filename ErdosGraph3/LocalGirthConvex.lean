import ErdosGraph3.LocalGirthPack
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convexity for the Moore bound with average degree

The function x log(x−1) is convex for x ≥ 2. It converts the
average log of a branching factor, weighted by degree, to a
bound in terms of the arithmetic mean degree.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

def entropy (x : ℝ) := x * log (x-1)
def gradient (x : ℝ) := log (x-1) + x/(x-1)
def curvature (x : ℝ) := (x-2)/(x-1)^2

lemma slope_at {x : ℝ} (l : 2 ≤ x) :
    HasDerivAt entropy (gradient x) x := by
  have h : x-1 ≠ 0 := by linarith
  have i := hasDerivAt_id' x
  have j := (i.sub_const 1).log h
  unfold entropy gradient
  convert! i.mul j using 1
  ring

lemma curve_at {x : ℝ} (l : 2 ≤ x) :
    HasDerivAt gradient (curvature x) x := by
  have h : x-1 ≠ 0 := by linarith
  have i := hasDerivAt_id' x
  have j := i.sub_const 1
  unfold gradient curvature
  convert! (j.log h).add (i.div j h) using 1
  field_simp
  ring

theorem entropy_convex : ConvexOn ℝ (Set.Ici 2) entropy := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := gradient) (f'' := curvature)
    (convex_Ici _) ?_ ?_ ?_ ?_
  · exact fun _ i => (slope_at i).continuousAt.continuousWithinAt
  · exact fun _ i => (slope_at (interior_subset i)).hasDerivWithinAt
  · exact fun _ i => (curve_at (interior_subset i)).hasDerivWithinAt
  exact fun _ i => div_nonneg (sub_nonneg.mpr (interior_subset i)) (sq_nonneg _)
#print axioms slope_at
#print axioms curve_at
#print axioms entropy_convex
end Bounds667.Growth
