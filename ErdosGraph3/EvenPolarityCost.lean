import ErdosGraph3.EvenPolarityLeftover

/-!
# A palette within a prescribed factor of the main term

If k extra colours cost at most (c^(−α)−1)q^m, the order
q^(m+1) is at least c times the total palette size to the
power 1/α.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

open Filter Real
open scoped Topology
variable {a b c x y : ℝ}

variable {ε : ℝ}

lemma residual (u : 0 < m) (s : 0 < c) (t : c < 1) :
    0 < (c^(power m))⁻¹ - 1 := by
  rw [sub_pos]
  exact one_lt_inv₀ (by positivity) |>.mpr (rpow_lt_one s.le t (power_pos u))

lemma restored (m q : ℕ) :
    ((q:ℝ)^(m+1))^(power m) = (q:ℝ)^m := by
  have e : (↑(m+1:ℕ):ℝ)*power m = m := by
    rw [power]
    field_simp
  rw [← Real.rpow_natCast_mul (by positivity),e,Real.rpow_natCast]

lemma pay (u : 0 < m) (s : 0 < c)
    (b : (k:ℝ) ≤ ((c^(power m))⁻¹ - 1)*(↑(q^m):ℝ)) :
    c*(↑(q^m+k):ℝ)^((power m)⁻¹) ≤ (↑(q^(m+1)):ℝ) := by
  have j := power_pos u
  have e : (↑(q^m+k):ℝ) ≤ (c^(power m))⁻¹*(q:ℝ)^m := by
    push_cast at b ⊢
    linarith only [b]
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) j).mp
  rw [Real.mul_rpow s.le (by positivity),← Real.rpow_mul (by positivity),inv_mul_cancel₀ j.ne',
    Real.rpow_one,Nat.cast_pow,restored]
  exact (le_inv_mul_iff₀ (by positivity : 0 < c^(power m))).mp e

#print axioms residual
#print axioms restored
#print axioms pay
end Bounds555
