import ErdosGraph3.LineDeficit

/-!
# Averaging the error inside and outside the support

On the support, half the one-step error cancels against the
average of its supported part up to a term linear in L. The
remaining average is bounded by reversibility and the weighted
error estimate. A separate estimate controls row deficits.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} {r : ℝ} {W : Density C} (B : Screen C r W)

def inside (x y : V) := B.S x y*B.err x y
def outsideErr (x y : V) := (1-B.S x y)*B.err x y
def noise (x y : V) := C.move B.outsideErr x y
def rest (x y : V) := C.move B.inside x y - B.err x y/2

theorem step_err (x y : V) :
    C.move B.err x y - B.err x y/2 = B.noise x y + B.rest x y := by
  have eq (u : V) : B.err u y = B.outsideErr u y + B.inside u y := by
    unfold outsideErr inside
    ring
  have h := (C.step x).congr eq
  rw [Law.add] at h
  change C.move B.err x y = B.noise x y+C.move B.inside x y at h
  rw [h,rest]
  ring

theorem inside_bounds (x y : V) : 0 ≤ B.inside x y ∧ B.inside x y ≤ 3*B.S x y := by
  unfold inside err
  rcases B.binary x y with h|h
  · simp [h]
  rw [h]
  constructor <;> linarith only [B.L_hi x y,B.L_lo x y]

theorem rest_bounds {x y : V} (h : B.S x y = 1) :
    -(3/2)*B.L x y ≤ B.rest x y ∧ B.rest x y ≤ (3/2)*B.L x y := by
  have lo : 0 ≤ C.move B.inside x y :=
    (C.step x).nnE fun z => (B.inside_bounds z y).1
  have hi := (C.step x).mono fun z => (B.inside_bounds z y).2
  rw [Law.left] at hi
  change C.move B.inside x y ≤ 3*B.L x y at hi
  rw [rest,err,h]
  constructor <;> linarith only [lo,hi]

theorem weighted_eq (x y : V) :
    B.L x y * B.outsideErr x y ^ 2 = B.weighted x y := by
  unfold weighted outsideErr
  rcases B.binary x y with h|h <;> simp [h]

theorem noise_gap :
    C.a.J (fun x y => B.S x y * B.noise x y ^ 2) ≤ (9/2)*(gap r-B.q) := by
  have e (x y : V) :
      B.S x y * B.noise x y ^ 2 ≤
        B.S x y * (C.step x).E (fun z => B.outsideErr z y ^ 2) :=
    mul_le_mul_of_nonneg_left ((C.step x).sq (fun z => B.outsideErr z y)) (B.lo x y)
  apply (C.a.jmono e).trans
  apply le_trans _ B.weighted_gap
  rw [C.a.jswap,C.a.jswap B.weighted]
  apply C.a.mono
  intro y
  have adj := C.self_adj (fun z => B.S z y) (fun z => B.outsideErr z y ^2)
  exact (adj.trans (C.a.congr fun z => B.weighted_eq z y)).le

theorem loss_sq (x : V) :
    B.size x * B.loss x ^ 2 ≤ (r^2/4)*B.loss x := by
  have lo := B.loss_lo x
  have h := mul_nonneg lo (sq_nonneg (B.loss x - r/2))
  rw [show B.size x = r-B.loss x by linarith only [B.loss_eq x]]
  linarith only [h]

theorem loss_sq_left :
    C.a.J (fun x y => B.S x y * B.loss x ^ 2) ≤ (r^2/4)*B.δ := by
  have h := C.a.mono B.loss_sq
  rw [Law.left,B.mean_loss] at h
  simpa only [Law.J,Law.right,size] using h

theorem loss_sq_right :
    C.a.J (fun x y => B.S x y * B.loss y ^ 2) ≤ (r^2/4)*B.δ := by
  rw [C.a.jswap]
  simpa only [B.sym] using B.loss_sq_left

theorem noise_bound (B : Screen C) :
    C.a.J (fun x y => B.S x y * B.noise x y ^ 2) ≤ (9/2)*(1/1000-B.q) := by
  convert B.noise_gap using 1
  norm_num [gap,p]

end Screen

#print axioms Screen.noise_gap

#print axioms Screen.rest_bounds
#print axioms Screen.noise_bound
#print axioms Screen.loss_sq_left
end Bounds934
