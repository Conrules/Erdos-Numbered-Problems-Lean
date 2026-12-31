import ErdosGraph3.PartiteContract

/-!
# Erdős 1158: a finite upper bound at the proposed scale

For all t,r ≥ 2 the main coefficient is 1/t!. The error is
a convex combination of two explicit terms and applies for
all positive host sizes, including smaller hosts than the box.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


theorem normalized (h : 0 < n) (p : 2 ≤ r) (j : ℕ) :
    mass n (j+2) (boxNumber n (j+2) r) * scale n r (j+1) ≤ 1 + error n r j := by
  induction j with
  | zero => simpa [error] using two_scaled h p
  | succ j ih =>
    have u : 0 < r := by omega
    let D := mass n (j+2) (boxNumber n (j+2) r)
    have z : 0 ≤ D := mass_nonneg ..
    have e := tangent u (mul_nonneg z (scale_pos h r (j+1)).le) (error_nonneg n j u) ih
    rw [Real.mul_rpow z (scale_pos h r (j+1)).le,← step_scale] at e
    have b := mul_le_mul_of_nonneg_right (mass_step h u (j+2)) (scale_pos h r (j+2)).le
    rw [add_mul] at b
    refine b.trans ((add_le_add_right e _).trans ?_)
    rw [add_left_comm]
    exact add_le_add_right (error_step u h j) _

theorem finite (h : 0 < n) (p : 2 ≤ r) (q : 2 ≤ t) :
    (t.factorial:ℝ)*boxNumber n t r ≤
      (1 + error n r (t-2))*(n:ℝ)^((t:ℝ)-((r:ℝ)^(t-1))⁻¹) := by
  have y := normalized h p (t-2)
  rw [Nat.sub_add_cancel q,show t-2+1 = t-1 by omega,mass,div_mul_eq_mul_div] at y
  rw [← scaled h,← mul_div_assoc]
  exact (le_div_iff₀ (scale_pos h r (t-1))).mpr
    ((div_le_iff₀ (by positivity)).mp y)

#print axioms normalized
#print axioms finite
end Bounds1158
