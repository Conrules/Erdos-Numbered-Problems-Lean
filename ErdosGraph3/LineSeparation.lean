import ErdosGraph3.LineDriftBound
import ErdosGraph3.LineSpread

/-!
# A rational contradiction at 50/149

The lower and upper bounds on the mean square of the biases are
incompatible even if the whole error budget is spent on missing
support. This uses a tangent at one half.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

abbrev ceilingRatio : ℝ := 50/149

theorem separate {q s δ t g a : ℝ}
    (e : δ = ceilingRatio-s)
    (hq : 0 ≤ q) (hg : 0 ≤ g)
    (hb : g+q+(1/2)*δ ≤ gap ceilingRatio)
    (lo : ceilingRatio*(2*(1/2)*(1-2*s+q-4*g) -
      (1/2)^2*(1-s) + (1-1/2)^2*t) ≤ t+δ)
    (hi : t ≤ 4*(a+(2*gap ceilingRatio)*q + gap ceilingRatio ^ 2 +
        ((1-ceilingRatio)/2+ceilingRatio/4)*δ + (1-ceilingRatio)*(2*q)))
    (ha : a ≤ ceilingRatio*(4*gap ceilingRatio - 2*q + 3*δ)) : False := by
  unfold gap ceilingRatio at *
  linarith only [e,hq,hg,hb,lo,hi,ha]

theorem Screen.impossible49 {V : Type*} [Fintype V] {C : Chain V}
    (B : Screen C ceilingRatio) : False :=
  separate B.δ_eq B.q_lo B.G_nn B.slack
    (B.spread_floor (by norm_num [ceilingRatio]) (show (0:ℝ) ≤ 1/2 by norm_num))
    (B.spread_ceiling (by norm_num [ceilingRatio]) (by norm_num [ceilingRatio,gap]))
    (B.drift_second (by norm_num [ceilingRatio]))

#print axioms separate
#print axioms Screen.impossible49
end Bounds934
