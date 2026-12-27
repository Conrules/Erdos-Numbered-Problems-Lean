import ErdosGraph3.LineTrace
import ErdosGraph3.LineTangent

/-!
# A lower bound for the mean square of the biases

Compare the two-step tangent estimate to the entrywise support
bound. At r = 1/3 with no deficit the resulting inequality would
force the mean square to be at least 2/33.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} (B : Screen C r)

theorem spread_step {c : ℝ} (hc : 0 ≤ c) :
    2*c*(1-2*B.s+B.q-4*C.a.J B.G) - c^2*(1-B.s) + (1-c)^2*B.spread
      ≤ C.star (fun x u v => C.form C.K (B.pair x u v)) := by
  have h := C.star_mono fun x u v => C.tangent (B.pair x u v) c
  rw [C.star_add,C.star_sub,C.star_left,C.star_left,C.star_left,B.star_diagonal] at h
  apply le_trans _ h
  exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left B.edge_floor
    (by positivity)) le_rfl) le_rfl

theorem spread_floor (hr : 0 ≤ r) {c : ℝ} (hc : 0 ≤ c) :
    r*(2*c*(1-2*B.s+B.q-4*C.a.J B.G) - c^2*(1-B.s) + (1-c)^2*B.spread)
      ≤ B.spread+B.δ :=
  (mul_le_mul_of_nonneg_left (B.spread_step hc) hr).trans B.via_support

end Screen

#print axioms Screen.spread_step
#print axioms Screen.spread_floor
end Bounds934
