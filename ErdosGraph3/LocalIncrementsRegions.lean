import ErdosGraph3.LocalIncrementsCount

/-!
# A linear count and triangular thresholds

There are at least p−2 strict comparisons for order p ≥ 2.
Up to the edge count choose(t,2) there are at least t−1
increases even in the limiting correction.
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
open Sphere (steps)
open scoped Topology

theorem regional (l : 2 ≤ p) (e : 1 ≤ a) (u : a ≤ b)
    (i : t < p) (h : t.choose 2 < b) :
    t ≤ a + #(rises (c p) a b) := by
  have v := at_order l e u
  have w := Propagation.floor h i
  have z := Propagation.cap (by omega : 1 ≤ p) e
  exact_mod_cast (show (t:ℝ) ≤ a + (#(rises (c p) a b):ℝ) by linarith only [v,w,z])

theorem limiting (e : 1 ≤ a) (u : a ≤ b) (h : t.choose 2 < b) :
    t ≤ a + #(rises sigma a b) := by
  have v := at_limit e u
  have w := (Propagation.interval h).1
  have z := (Propagation.interval (t := 0) (q := a) (by simpa using (show 0 < a from e))).2
  exact_mod_cast (show (t:ℝ) ≤ a + (#(rises sigma a b):ℝ) by linarith only [v,w,z])

/-- A linear number of strict adjacent comparisons for every order. -/
theorem linear (l : 2 ≤ p) : p-2 ≤ #(steps p) := by
  have a : 1 ≤ Sphere.endpoint p := by unfold Sphere.endpoint;omega
  have t := regional l le_rfl a (by omega : p-1 < p) (Nat.lt_succ_self _)
  change p-2 ≤ #(rises (c p) 1 (Sphere.endpoint p))
  omega

theorem triangular (t : ℕ) :
    t-1 ≤ #(rises sigma 1 (t.choose 2 + 1)) := by
  have a := limiting (b := t.choose 2 + 1) le_rfl (by omega) (Nat.lt_succ_self (t.choose 2)) (t := t)
  omega

#print axioms regional
#print axioms limiting
#print axioms linear
#print axioms triangular
end Bounds667.Increments
