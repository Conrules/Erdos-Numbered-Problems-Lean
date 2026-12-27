import ErdosGraph3.LineColour

/-!
# Edges outside a support row

If x misses both ends of a transition yz then each neighbour u
of x must hit at least one of y and z. The average product of
the two signs is therefore 2(L(x,y)+L(x,z))-3. A tangent bound
for its square retains the full contribution of such edges up
to a penalty measured by the two orientations of the stripe.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem sign_pair {x u y z : V} (hx : 0 < C.w x u) (hy : 0 < C.w y z)
    (ey : B.S x y = 0) (ez : B.S x z = 0) :
    B.colour x u y * B.colour x u z = 2*(B.S u y+B.S u z)-3 := by
  have h := B.cover x u y z hx hy
  rcases B.binary u y with a|a
  · rcases B.binary u z with b|b
    · linarith only [h,ey,ez,a,b]
    norm_num [colour,alive,sign,ey,ez,a,b]
  rcases B.binary u z with b|b <;> norm_num [colour,alive,sign,ey,ez,a,b]

theorem signal_edge {x y z : V} (hy : 0 < C.w y z)
    (ey : B.S x y = 0) (ez : B.S x z = 0) :
    B.signal x y z = 2*(B.L x y+B.L x z)-3 := by
  have e : B.signal x y z = (C.step x).E (fun u => 2*(B.S u y+B.S u z)-3) := by
    apply le_antisymm
    · exact C.step_le x fun _ hx => (B.sign_pair hx hy ey ez).le
    exact C.step_le x fun _ hx => (B.sign_pair hx hy ey ez).ge
  rw [e,Law.sub,Law.left,Law.add,Law.const]
  rfl

theorem signal_floor (x y z : V) (hy : 0 < C.w y z) :
    B.alive x y * B.alive x z - 2*(B.stripe x y z+B.stripe x z y)
      ≤ B.signal x y z ^ 2 := by
  rcases B.binary x y with a|a
  · rcases B.binary x z with b|b
    · rw [B.signal_edge hy a b]
      unfold stripe alive
      rw [a,b]
      linarith only [sq_nonneg (B.L x y+B.L x z-1)]
    simpa only [stripe,alive,b,sub_self,mul_zero,zero_mul,add_zero,sub_zero]
      using sq_nonneg (B.signal x y z)
  simpa only [stripe,alive,a,sub_self,mul_zero,zero_mul,add_zero,sub_zero]
    using sq_nonneg (B.signal x y z)

theorem bare_edge (x y : V) :
    (C.step y).E (fun z => B.alive x y * B.alive x z) =
      1-B.S x y-B.L y x+B.S x y*B.L y x := by
  have e (z : V) : B.alive x z = 1-B.S z x := by rw [alive,B.sym x z]
  rw [Law.left,(C.step y).congr e,Law.sub,Law.const]
  change B.alive x y * (1-B.L y x) = _
  rw [alive]; ring

theorem row_floor (x : V) :
    C.a.E (fun y => 1-B.S x y-B.L y x+B.S x y*B.L y x) -
      4*C.a.E (B.test x) ≤
      C.a.E (fun y => (C.step y).E (fun z => B.signal x y z ^ 2)) := by
  have e := C.a.mono fun y => C.step_le y (fun z h => B.signal_floor x y z h)
  simp only [Law.sub,Law.left,Law.add] at e
  have a := C.a.congr (B.bare_edge x)
  rw [← C.edge_reverse (B.stripe x),C.a.congr (B.stripe_mean x)] at e
  simp only [Law.sub,Law.left,Law.add] at a ⊢
  linarith only [a,e]

end Screen

#print axioms Screen.sign_pair
#print axioms Screen.signal_edge
#print axioms Screen.signal_floor
#print axioms Screen.row_floor
end Bounds934
