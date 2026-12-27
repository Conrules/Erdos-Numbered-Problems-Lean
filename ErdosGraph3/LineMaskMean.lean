import ErdosGraph3.LineTrace
import ErdosGraph3.LineCentred
import ErdosGraph3.LineDeficit

/-!
# Mean error of support masks

The mask error is minus one third of the transposed support
error. The edge bound for the product patterns controls the
mean gain relative to one half.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def maskErr (x : V) := C.energy (C.maskError (B.alive x))
def patternGain (x u v : V) := C.gain (B.pair x u v)

theorem pair_support (x u v y : V) : B.pair x u v y * B.alive x y = B.pair x u v y := by
  rw [B.pair_eq,mul_right_comm,← pow_two,B.alive_sq]

theorem pair_energy (x u v : V) : C.energy (B.pair x u v) = 1-B.size x := by
  unfold Chain.energy
  simp_rw [B.pair_sq]
  exact B.alive_row x

theorem pair_energy_le (x u v : V) : C.energy (B.pair x u v) ≤ 1 := by
  rw [B.pair_energy]
  exact sub_le_self _ (B.size_lo x)

theorem mask_identity (x y : V) :
    C.maskError (B.alive x) y = (-1/3)*B.err y x := by
  have e : C.act (B.alive x) y = 1-B.L y x := by
    have a (z : V) : B.alive x z = 1-B.S z x := by rw [alive,B.sym x z]
    rw [Chain.act,(C.step y).congr a,Law.sub,Law.const]
    rfl
  rw [Chain.maskError,Chain.mix,e,alive,err,B.sym x y]
  ring

theorem mask_mean : C.a.E B.maskErr ≤ gap r := by
  have e (x y : V) : C.maskError (B.alive x) y ^ 2 = (1/9)*B.err y x ^ 2 := by
    rw [B.mask_identity]; ring
  change C.a.J (fun x y => C.maskError (B.alive x) y ^ 2) ≤ gap r
  rw [C.a.jcongr e,Law.jleft,← C.a.jswap (fun x y => B.err x y ^ 2)]
  have h := B.mse_gap
  unfold mse at h
  linarith only [h]

theorem pattern_gain :
    -(5*gap r) ≤ C.star B.patternGain := by
  have e (x u v : V) : B.patternGain x u v = C.form C.w (B.pair x u v) -
      (1/2)*C.a.E (fun y => B.pair x u v y ^ 2) := by
    rw [patternGain,Chain.gain,C.ray_one,Chain.energy]
  rw [C.star_eq e,C.star_sub,C.star_left,B.star_diagonal]
  have b := B.slack
  unfold gap at b ⊢
  linarith only [b,B.edge_floor,B.δ_eq,B.q_lo,B.δ_lo]

end Screen

#print axioms Screen.pair_energy
#print axioms Screen.mask_identity
#print axioms Screen.mask_mean
#print axioms Screen.pattern_gain
end Bounds934
