import ErdosGraph3.PartiteSecondStart

/-!
# A two-term estimate for every uniformity

The leading relative error is (r−1)/(2r^(t−2)x),
where x = n^(1/r). The remaining terms in the bound
are uniform in the number of parts.
-/

noncomputable section
namespace Bounds1158.Second
open Finset Filter Bounds1158.Matrix Bounds714.Second
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k l : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma iterated (h : 0 < n) (p : 2 ≤ r) (l : ℕ) :
    mass n (l+2) (boxNumber n (l+2) r) * scale n r (l+1) ≤ 1 + bound n r l := by
  induction l with
  | zero => simpa [bound] using start h p
  | succ l ih =>
    have u : 0 < r := by omega
    let B := mass n (l+2) (boxNumber n (l+2) r)
    have z : 0 ≤ B := mass_nonneg ..
    have e := Bounds1158.tangent u (mul_nonneg z (scale_pos h r (l+1)).le) (bound_nonneg p n l) ih
    rw [Real.mul_rpow z (scale_pos h r (l+1)).le,← step_scale] at e
    have b := mul_le_mul_of_nonneg_right (mass_step h u (l+2)) (scale_pos h r (l+2)).le
    rw [add_mul] at b
    refine b.trans ((add_le_add_right e _).trans ?_)
    rw [add_left_comm]
    exact add_le_add_right (step u h l) _

theorem finite_upper (h : 0 < n) (p : 2 ≤ r) (q : 2 ≤ t) :
    (t.factorial:ℝ)*boxNumber n t r ≤ (1 + bound n r (t-2))*(n:ℝ)^(target t r) := by
  have y := iterated h p (t-2)
  rw [Nat.sub_add_cancel q,show t-2+1 = t-1 by omega,mass,div_mul_eq_mul_div] at y
  rw [target_eq q,← scaled h,← mul_div_assoc]
  exact (le_div_iff₀ (scale_pos h r (t-1))).mpr
    ((div_le_iff₀ (by positivity)).mp y)

#print axioms iterated
#print axioms finite_upper
end Bounds1158.Second
