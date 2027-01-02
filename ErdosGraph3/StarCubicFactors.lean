import ErdosGraph3.StarCubicContact

/-!
# Prime divisors of component sizes

Any prime divisor above ten would propagate across edges
by degree balance, and hence to every part. The total number
of vertices rules this out.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


variable (h : Near G 19 3)
include h

theorem div_adj (p : n.Prime) (l : 10 < n)
    (d : n ∣ #(cell G i)) (a : G.Adj i j) : n ∣ #(cell G j) := by
  have t := dvd_mul_of_dvd_left d (toCell G i j)
  rw [double h] at t
  exact (p.dvd_mul.mp t).resolve_right fun w =>
    (not_le_of_gt l) ((Nat.le_of_dvd (pos a.symm) w).trans (ten h j i))

theorem div_all (p : n.Prime) (l : 10 < n)
    (d : n ∣ #(cell G i)) (j : V) : n ∣ #(cell G j) := by
  by_cases e : i ∈ cell G j
  · rwa [same e]
  have a : ¬ (gap G).Adj j i := fun w => e (in_cell.mpr w.reachable)
  rw [gap_iff] at a
  push Not at a
  obtain ⟨z,u,v⟩ := a (by rintro rfl; exact e (self _ _))
  exact div_adj h p l (div_adj h p l d v) u.symm

theorem factors (p : n.Prime) (d : n ∣ #(cell G i)) : n ≤ 10 := by
  by_contra! l
  have w : n ∣ ∑ S ∈ parts G, #S := by
    refine dvd_sum fun S a => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    exact div_all h p l d j
  rw [count,h.size] at w
  change n ∣ 384 at w
  have f : n ∣ 2^7 * 3 := w
  rcases p.dvd_mul.mp f with b|b
  · have r := Nat.le_of_dvd (by decide : 0 < 2) (p.dvd_of_dvd_pow b)
    omega
  have r := Nat.le_of_dvd (by decide : 0 < 3) b
  omega
end Lift

#print axioms Lift.div_all
#print axioms Lift.factors
end Bounds552.Cubic
