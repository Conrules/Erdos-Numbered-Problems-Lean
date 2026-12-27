import ErdosGraph3.LineLongIndependent
import ErdosGraph3.LineRate

/-!
# An upper bound starting at the support time

Decompose the transported density into a function bounded by
one and a nonnegative remainder of mean δ. This transfers the
independent estimate to every later even time.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem carry_split (i : ℕ) (x y : V) :
    r*C.carry i W.K x y = C.carry i B.S x y + C.carry i B.D x y := by
  have e := congrArg (fun f => C.go i f x) (funext fun z => B.moved_delta z y)
  rw [C.go_scale,C.go_plus] at e
  exact e

theorem rate_point (hr : r ≤ 17/50) (i : ℕ) (x y : V) :
    r*(C.carry i W.K x y*B.Z x y ^ 2) ≤ B.Z x y ^ 2 + 5*C.carry i B.D x y := by
  rw [← mul_assoc,B.carry_split,add_mul]
  exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (C.carry_hi B.hi i x y))
    ((mul_le_mul_of_nonneg_left (B.gram_cap hr x y) (C.carry_nn B.D_lo i x y)).trans_eq
      (mul_comm _ _))

theorem rate_upper {j k i : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i) (hr : r ≤ 17/50) :
    B.rate j ≤ 12*(1/4)^k + 1356*gap r := by
  have h := C.a.jmono (B.rate_point hr i)
  rw [Law.jleft,Law.jadd,Law.jleft,C.carry_mean] at h
  change r*B.M (C.carry i W.K) ≤ B.independent+5*B.δ at h
  rw [← B.rate_time hw hi] at h
  have lo : 1/3 ≤ r := by
    have n := B.budget_nn
    unfold gap at n
    linarith only [n]
  have z : 0 ≤ B.rate j := C.a.jnn fun _ _ => C.energy_nn _
  linarith only [h,B.independent_hi hw hr,B.budget,B.q_lo,mul_le_mul_of_nonneg_right lo z]

end Screen

#print axioms Screen.carry_split
#print axioms Screen.rate_upper
end Bounds934
