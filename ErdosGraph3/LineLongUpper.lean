import ErdosGraph3.LineMixedForm
import ErdosGraph3.LineHit

/-!
# Testing the shifted energy on two consecutive pairs

For 2j at or beyond the support time, two applications of the
density estimate control the variance. The free parameter b
lets us balance the small mean of the affinity against the
error budget.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

include B in
theorem budget_nn : 0 ≤ gap r :=
  (add_nonneg B.q_lo (mul_nonneg (by norm_num) B.δ_lo)).trans B.budget

theorem spread_nn : 0 ≤ B.spread :=
  C.a.nnE fun x => (C.step x).jnn fun _ _ => sq_nonneg _

theorem hit_form {j k i : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i) :
    B.testPower j = B.hit (i+2) + (1/2)*B.hit (i+1) +
      (1/2)*(B.hit (i+1) + (1/2)*B.hit i) := by
  have h := C.star_eq fun x u v => C.paired_moments hw hi (B.pair x u v)
  rw [C.star_add,C.star_add,C.star_left,C.star_left,C.star_add,C.star_left,
    B.exchange,B.exchange,B.exchange] at h
  exact h

theorem long_upper {j k i : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i)
    {b : ℝ} (hb : 0 ≤ b) (hc : b ≤ 1/24) :
    b*B.testVar j ≤ (9/4)*b^2*B.spread + 3*gap r := by
  have h := B.hit_pair i hb
  have h' := B.hit_pair (i+1) hb
  have d := mul_le_mul_of_nonneg_left B.budget hb
  have q := mul_nonneg hb B.q_lo
  have e := mul_le_mul_of_nonneg_right hc B.budget_nn
  have g := mul_nonneg (mul_nonneg hb B.budget_nn) B.spread_nn
  have p := mul_nonneg (sq_nonneg b) B.spread_nn
  have n := B.budget_nn
  have a : (2*r)*(b*B.testVar j) ≤ (3/2)*b^2*B.spread+2*gap r := by
    rw [testVar,B.hit_form hw hi]
    unfold gap at h h' d e g n ⊢
    linarith only [h,h',d,q,e,g,n]
  have rlo : 1/3 ≤ r := by unfold gap at n; linarith only [n]
  by_cases he : 0 ≤ b*B.testVar j
  · have y := mul_le_mul_of_nonneg_right rlo he
    linarith only [a,y]
  linarith only [he,p,n]

end Screen

#print axioms Screen.hit_form
#print axioms Screen.long_upper
end Bounds934
