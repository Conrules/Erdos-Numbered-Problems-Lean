import ErdosGraph3.LineColour

/-!
# Disagreement of the sign patterns

The bias on the complement of the central row is controlled by
the total disagreement of the two tips and the disagreement
masked out by the central row. Each masked contribution is
charged to a pair of overlapping adjacent support rows.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def mismatch (u v y : V) := B.S u y+B.S v y-2*(B.S u y*B.S v y)
def drift (u v : V) := r-C.a.E (B.mismatch u v)
def leak (x u v : V) := C.a.E fun y => B.S x y*B.mismatch u v y
def overlap (u v : V) := C.a.E fun y => B.S u y*B.S v y

theorem mismatch_range (u v y : V) :
    0 ≤ B.mismatch u v y ∧ B.mismatch u v y ≤ B.S u y + B.S v y := by
  rcases B.binary u y with a|a <;> rcases B.binary v y with b|b <;>
    norm_num [mismatch,a,b]

theorem drift_range (u v : V) : -r ≤ B.drift u v ∧ B.drift u v ≤ r := by
  have low := C.a.nnE fun y => (B.mismatch_range u v y).1
  have high := C.a.mono fun y => (B.mismatch_range u v y).2
  rw [Law.add] at high
  change C.a.E (B.mismatch u v) ≤ B.size u + B.size v at high
  unfold drift
  constructor <;> linarith only [low,high,B.size_hi u,B.size_hi v]

theorem bias_eq (x u v : V) : B.bias x u v =
    2*(B.drift u v - gap r + B.loss x/2 + B.leak x u v) := by
  have e (y : V) : B.pair x u v y =
      1 - B.S x y - 2*B.mismatch u v y + 2*(B.S x y*B.mismatch u v y) := by
    rw [B.pair_eq]
    unfold alive sign mismatch
    ring
  rw [bias,C.a.congr e,Law.add,Law.sub,Law.sub,Law.const,
    Law.left,Law.left,B.loss_eq]
  unfold drift gap size leak
  ring

theorem leak_range (x u v : V) :
    0 ≤ B.leak x u v ∧ B.leak x u v ≤ B.overlap x u + B.overlap x v := by
  refine ⟨C.a.nnE fun y => mul_nonneg (B.lo x y) (B.mismatch_range u v y).1,?_⟩
  unfold overlap
  rw [← Law.add]
  apply C.a.mono
  intro y
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (B.mismatch_range u v y).2 (B.lo x y)

theorem adjacent_overlap :
    C.a.E (fun x => (C.step x).E (B.overlap x)) = B.q := by
  apply C.a.congr
  intro x
  change (C.step x).E (fun u => C.a.E (fun y => B.S x y * B.S u y)) = _
  rw [(C.step x).commute C.a]
  exact C.a.congr fun y => (C.step x).left _ _

theorem leak_mean : C.star B.leak ≤ 2*B.q := by
  have h := C.star_mono fun x u v => (B.leak_range x u v).2
  rw [C.star_add,C.star_first,C.star_last,B.adjacent_overlap] at h
  linarith only [h]

end Screen

#print axioms Screen.drift_range
#print axioms Screen.bias_eq
#print axioms Screen.adjacent_overlap
#print axioms Screen.leak_mean
end Bounds934
