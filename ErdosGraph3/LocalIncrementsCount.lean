import ErdosGraph3.LocalIncrementsUnit
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Counting strict rises by telescoping

An increment is at most one and vanishes unless the
exponent rises strictly. Apply this to both finite orders
and the limiting correction.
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

def rises (f : ℕ → ℝ) (a b : ℕ) := (Ico a b).filter fun q => f q < f (q+1)

theorem telescope {f : ℕ → ℝ} (u : a ≤ b)
    (h : ∀ q ∈ Ico a b, f (q+1) ≤ f q + 1) :
    f b - f a ≤ (#(rises f a b):ℝ) := by
  have w : ∑ q ∈ Ico a b, (f (q+1) - f q) ≤
      ∑ q ∈ Ico a b, if f q < f (q+1) then (1:ℝ) else 0 := by
    apply sum_le_sum
    intro q i
    split
    · linarith only [h q i]
    exact sub_nonpos.mpr (le_of_not_gt (by assumption))
  rw [sum_Ico_sub f u,sum_boole] at w
  exact w

theorem at_order (l : 2 ≤ p) (e : 1 ≤ a) (u : a ≤ b) :
    saving b p - saving a p ≤ (#(rises (c p) a b):ℝ) := by
  have t := telescope (f := fun q => saving q p) u fun _ i =>
    unit_step l (e.trans (mem_Ico.mp i).1)
  have r : rises (fun q => saving q p) a b = rises (c p) a b := by
    apply filter_congr
    intro q i
    have g := e.trans (mem_Ico.mp i).1
    exact strict_iff (by omega) g (by omega)
  rwa [r] at t

theorem at_limit (e : 1 ≤ a) (u : a ≤ b) :
    sigma b - sigma a ≤ (#(rises sigma a b):ℝ) :=
  telescope u fun _ i => limit_step (e.trans (mem_Ico.mp i).1)

#print axioms telescope
#print axioms at_order
#print axioms at_limit
end Bounds667.Increments
