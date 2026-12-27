import ErdosGraph3.LineLongUpper

/-!
# Testing on the complement in one coordinate

The affinity vanishes whenever the sampled centre sees either
endpoint. Retaining one of these exclusions sharpens its upper
bound from one to the complementary row mass.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem affinity_mask (y z : V) : B.affinity y z ≤ 1-B.size y := by
  have m (x : V) : B.signal x y z ^ 2 ≤ B.alive y x := by
    have t := (B.signal_bound x y z).trans
      (mul_le_of_le_one_right (B.alive_lo x y) (B.alive_hi x z))
    rwa [alive,B.sym x y] at t
  exact (C.a.mono m).trans_eq (B.alive_row y)

theorem affinity_sq (x y : V) :
    B.affinity x y ^ 2 ≤ (2/3)*B.affinity x y + B.loss x := by
  have lo := B.budget_nn
  unfold gap at lo
  obtain ⟨a,b⟩ := B.affinity_range x y
  have m : B.affinity x y ≤ 2/3+B.loss x := by
    rw [B.loss_eq]
    linarith only [B.affinity_mask x y,lo]
  have e := mul_le_mul_of_nonneg_right m a
  have s := mul_le_of_le_one_right (B.loss_lo x) b
  linarith only [e,s]

theorem fine_point (i : ℕ) {b : ℝ} (hb : 0 ≤ b) (x y : V) :
    (2*b*r)*(C.carry (i+1) W.K x y*B.affinity x y +
      (1/2)*(C.carry i W.K x y*B.affinity x y)) ≤
    (b+(2/3)*b^2)*B.affinity x y + b^2*B.loss x + (1/9)*C.carry i B.err x y ^ 2 +
      (2*b)*C.carry (i+1) B.D x y + b*C.carry i B.D x y := by
  have hi := (B.affinity_range x y).2
  have m := congrArg (fun z => (2*b)*z*B.affinity x y) (B.mixed_carry i x y)
  have t (j : ℕ) := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (C.carry_nn B.D_lo j x y) hi) hb
  have a := mul_le_mul_of_nonneg_left (B.affinity_sq x y) (sq_nonneg b)
  have d := sq_nonneg (b*B.affinity x y-(1/3)*C.carry i B.err x y)
  linarith only [m,t i,t (i+1),a,d]

theorem fine_hit (i : ℕ) {b : ℝ} (hb : 0 ≤ b) (hc : b ≤ 1/24) :
    (2*b*r)*(B.hit (i+1)+(1/2)*B.hit i) ≤
      (b+(2/3)*b^2)*B.spread + (4/3)*gap r := by
  have h := C.a.jmono (B.fine_point i hb)
  rw [Law.jleft,Law.jadd,Law.jleft,Law.jadd,Law.jadd,Law.jadd,Law.jadd,Law.jleft,
    B.total_affinity,Law.jleft,Law.jrow,B.mean_loss,Law.jleft,Law.jleft,Law.jleft,
    C.carry_mean,C.carry_mean] at h
  have m := (C.carry_square i B.err).trans B.mse_gap
  have u := mul_le_mul_of_nonneg_right hc B.δ_lo
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hc 2) B.δ_lo
  have t := B.budget
  unfold hit
  unfold δ at u v t h
  linarith only [m,h,u,v,t,B.q_lo,B.budget_nn]

end Screen

#print axioms Screen.affinity_mask
#print axioms Screen.affinity_sq
#print axioms Screen.fine_hit
end Bounds934
