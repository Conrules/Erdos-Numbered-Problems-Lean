import ErdosGraph3.LineTransport
import ErdosGraph3.LineLongLower

/-!
# Two consecutive transition densities tested on the affinity

The sum of the later density and half the earlier density is
nearly constant. The affinity takes values in [0,1], so the
quadratic penalty for testing it is at most its own mean.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def hit (i : ℕ) := C.a.J fun x y => C.carry i W.K x y*B.affinity x y

theorem moved_delta (x y : V) :
    r*W.K x y = B.S x y+B.D x y := by rw [D]; ring

theorem mixed_density (x y : V) :
    r*(C.move W.K x y + (1/2)*W.K x y) =
      1/2 + (1/3)*B.err x y + C.move B.D x y + (1/2)*B.D x y := by
  have e := (C.step x).congr fun u => B.moved_delta u y
  rw [Law.left,Law.add] at e
  change r*C.move W.K x y = B.L x y + C.move B.D x y at e
  rw [err]
  linarith only [e,B.moved_delta x y]

theorem mixed_carry (i : ℕ) (x y : V) :
    r*(C.carry (i+1) W.K x y + (1/2)*C.carry i W.K x y) =
      1/2 + (1/3)*C.carry i B.err x y + C.carry (i+1) B.D x y +
      (1/2)*C.carry i B.D x y := by
  rw [C.carry_more,C.carry_more]
  have e := congrArg (fun f => C.go i f x) (funext fun z => B.mixed_density z y)
  simp only [C.go_scale,C.go_plus,C.go_const] at e
  exact e

theorem hit_point (i : ℕ) {b : ℝ} (hb : 0 ≤ b) (x y : V) :
    (2*b*r)*(C.carry (i+1) W.K x y*B.affinity x y +
      (1/2)*(C.carry i W.K x y*B.affinity x y)) ≤
    (b+b^2)*B.affinity x y + (1/9)*C.carry i B.err x y ^ 2 +
      (2*b)*C.carry (i+1) B.D x y + b*C.carry i B.D x y := by
  obtain ⟨lo,hi⟩ := B.affinity_range x y
  have m := congrArg (fun z => (2*b)*z*B.affinity x y) (B.mixed_carry i x y)
  have t (j : ℕ) := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (C.carry_nn B.D_lo j x y) hi) hb
  have a := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right lo hi) (sq_nonneg b)
  have d := sq_nonneg (b*B.affinity x y-(1/3)*C.carry i B.err x y)
  linarith only [m,t i,t (i+1),a,d]

theorem hit_pair (i : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (2*b*r)*(B.hit (i+1)+(1/2)*B.hit i) ≤
      (b+b^2)*B.spread + gap r + (3*b)*B.δ := by
  have h := C.a.jmono (B.hit_point i hb)
  rw [Law.jleft,Law.jadd,Law.jleft,Law.jadd,Law.jadd,Law.jadd,Law.jleft,
    B.total_affinity,Law.jleft,Law.jleft,Law.jleft,C.carry_mean,C.carry_mean] at h
  have m := (C.carry_square i B.err).trans B.mse_gap
  unfold hit δ
  linarith only [m,h]

end Screen

#print axioms Screen.mixed_carry
#print axioms Screen.hit_pair
end Bounds934
