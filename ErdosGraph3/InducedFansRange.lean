import ErdosGraph3.InducedFansLower
import ErdosGraph3.InducedPairsPeel

/-!
# Sharp leading term for n much larger than k squared

The parity constructions and the paired deletion upper bound
locate twice the maximum number of missing edges between
3n−5 and 3n+k²−2k−3 above the logarithm-squared threshold.
-/

noncomputable section
namespace Bounds614.Fans
open Finset SimpleGraph Real
open scoped Classical

open Balls (omitted)
variable {k n r : ℕ}

theorem complement_range (l : k+1 ≤ n) (a : n < 2^r) (p : Series.threshold r ≤ k+2) :
    3*n ≤ 2*omitted n k + 5 ∧
      2*omitted n k + 2*k + 3 ≤ 3*n + k*k := by
  have u : 3 ≤ k := by unfold Series.threshold at p; nlinarith
  refine ⟨erdos614_lower (by omega) (by omega),?_⟩
  have w := Series.erdos614_upper l a p
  have q := twice (k+1)
  have e := Nat.sub_add_cancel l
  nlinarith

/-- A relative estimate when n is large compared with the square
of k. The integer t controls the error on both sides. -/
theorem relative (l : k+1 ≤ n) (a : n < 2^r) (p : Series.threshold r ≤ k+2)
    (t : ℕ) (u : t*(k*k) ≤ n) :
    (3*t-1)*n ≤ t*(2*omitted n k) ∧ t*(2*omitted n k) ≤ (3*t+1)*n := by
  obtain ⟨c,d⟩ := complement_range l a p
  have h : 3 ≤ k := by unfold Series.threshold at p; nlinarith
  have z := Nat.mul_le_mul_left t (show 5 ≤ k*k by nlinarith)
  have j := Nat.mul_le_mul_left t c
  have b := Nat.mul_le_mul_left t (show 2*omitted n k ≤ 3*n+k*k by omega)
  rw [Nat.sub_mul,add_mul]
  rw [mul_add] at b j
  constructor
  · apply Nat.sub_le_iff_le_add.mpr
    nlinarith
  nlinarith

#print axioms complement_range
#print axioms relative
end Bounds614.Fans
