import ErdosGraph3.LineOpposite
import ErdosGraph3.LineAffinity

/-!
# The first moment of the product patterns

By averaging over stationary edges the penalty becomes exactly
four times the mean of G. Both edge orientations are needed.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def angled (x y : V) := B.S x y * B.L y x

theorem angled_mean : C.a.J B.angled = B.q := by
  rw [C.a.jswap,q]
  exact C.a.jcongr fun x y => by rw [angled,B.sym y x]

theorem test_mean : C.a.J B.G = C.a.J B.test := by
  change C.a.J (fun x y => (1/2:ℝ)*(B.test x y+B.test y x)) = _
  rw [Law.jleft,Law.jadd,← C.a.jswap B.test]
  ring

theorem edge_affinity :
    C.a.E (fun x => C.a.E (fun y => (C.step y).E (fun z => B.signal x y z^2))) =
      C.a.J (fun y z => C.w y z * B.affinity y z) := by
  simp only [C.step_E]
  change C.a.E (fun x => C.a.J (fun y z => C.w y z * B.signal x y z ^ 2)) = _
  rw [C.a.cross C.a (fun x y z => C.w y z * B.signal x y z ^ 2)]
  exact C.a.jcongr fun y z => C.a.left _ _

theorem edge_floor :
    1-2*B.s+B.q-4*C.a.J B.G ≤ C.star (fun x u v => C.form C.w (B.pair x u v)) := by
  have h := C.a.mono B.row_floor
  rw [Law.sub,Law.left,B.edge_affinity] at h
  change C.a.J (fun x y => 1-B.S x y-B.L y x+B.angled x y) -
    4*C.a.J B.test ≤ _ at h
  rw [Law.jadd,Law.jsub,Law.jsub,Law.jconst,← C.a.jswap B.L,
      B.L_mean,B.angled_mean] at h
  rw [B.exchange,B.test_mean]
  unfold s at h ⊢
  linarith only [h]

end Screen

#print axioms Screen.angled_mean
#print axioms Screen.test_mean
#print axioms Screen.edge_floor
end Bounds934
