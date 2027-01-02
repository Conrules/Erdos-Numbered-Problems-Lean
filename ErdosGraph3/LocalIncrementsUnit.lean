import ErdosGraph3.LocalIncrementsAverage

/-!
# A uniform bound on each increment

Increasing q by one increases the reciprocal correction by at
most one. More generally the same bound holds over any block
covered by the deletion average.
-/

noncomputable section
namespace Bounds667.Increments
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Propagation (saving sigma positive converges)
open Sphere (endpoint steps)
open scoped Topology

theorem distance (a : 1 ≤ p) (e : 1 ≤ q) (h : (p-1)*d < 2*q) :
    saving (q+(d+1)) (p+1) ≤ saving q (p+1) + 1 := by
  have j := one_div_le_one_div_of_le
    (positive (by omega : 1 ≤ p+1) (by omega : 1 ≤ q+(d+1))) (diagonal a h)
  have t := Propagation.reciprocal a e 1
  rw [Nat.cast_one] at t
  unfold saving
  linarith only [j,t]

theorem unit_step (a : 2 ≤ p) (e : 1 ≤ q) :
    saving (q+1) p ≤ saving q p + 1 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  exact distance (d := 0) (by omega) e (by omega)

theorem limit_step (e : 1 ≤ q) : sigma (q+1) ≤ sigma q + 1 := by
  refine le_of_tendsto_of_tendsto (converges (by omega : 1 ≤ q+1))
    ((converges e).add_const 1) ?_
  filter_upwards [eventually_ge_atTop 2] with p a
  exact unit_step a e

theorem strict_iff (l : 1 ≤ p) (e : 1 ≤ q) (a : 1 ≤ r) :
    saving q p < saving r p ↔ c p q < c p r := by
  rw [saving,saving,sub_lt_sub_iff_left]
  exact one_div_lt_one_div (positive l a) (positive l e)

#print axioms distance
#print axioms unit_step
#print axioms limit_step
#print axioms strict_iff
end Bounds667.Increments
