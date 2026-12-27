import ErdosGraph3.LineStar
import ErdosGraph3.LineCover

/-!
# Signs on the complement of a support row

For a star with centre x, each neighbour u gives a sign pattern on
the complement of the row S(x,·). The pattern is zero on that row.
Two conditionally independent neighbours define a product pattern.
Its mean square is the quantity compared in the two estimates.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def alive (x y : V) := 1-B.S x y
def sign (u y : V) := 1-2*B.S u y
def colour (x u y : V) := B.alive x y * B.sign u y
def pair (x u v y : V) := B.colour x u y * B.colour x v y
def bias (x u v : V) := C.a.E (B.pair x u v)
def spread := C.star fun x u v => B.bias x u v ^ 2

def signal (x y z : V) :=
  (C.step x).E fun u => B.colour x u y * B.colour x u z
def affinity (y z : V) := C.a.E fun x => B.signal x y z ^ 2

theorem alive_lo (x y : V) : 0 ≤ B.alive x y := sub_nonneg.mpr (B.hi x y)
theorem alive_hi (x y : V) : B.alive x y ≤ 1 := sub_le_self _ (B.lo x y)
theorem alive_row (x : V) : C.a.E (B.alive x) = 1-B.size x := by
  change C.a.E (fun y => 1-B.S x y) = _
  rw [Law.sub,Law.const,size]

theorem alive_sq (x y : V) : B.alive x y ^ 2 = B.alive x y := by
  rcases B.binary x y with h|h <;> norm_num [alive,h]

theorem sign_sq (x y : V) : B.sign x y ^ 2 = 1 := by
  rcases B.binary x y with h|h <;> norm_num [sign,h]

theorem pair_eq (x u v y : V) :
    B.pair x u v y = B.alive x y * (B.sign u y * B.sign v y) := by
  rw [pair,colour,colour,mul_mul_mul_comm,← pow_two,B.alive_sq]

theorem pair_sq (x u v y : V) : B.pair x u v y ^ 2 = B.alive x y := by
  rw [B.pair_eq,mul_pow,mul_pow,B.sign_sq,B.sign_sq,B.alive_sq,mul_one,mul_one]

theorem bias_hi (x u v : V) : B.bias x u v ≤ 1-B.size x := by
  rw [← B.alive_row]
  apply C.a.mono
  intro y
  rw [B.pair_eq]
  apply mul_le_of_le_one_right (B.alive_lo x y)
  rcases B.binary u y with a|a <;> rcases B.binary v y with b|b <;> norm_num [sign,a,b]

theorem signal_bound (x y z : V) : B.signal x y z ^ 2 ≤ B.alive x y * B.alive x z := by
  refine ((C.step x).sq (fun u => B.colour x u y * B.colour x u z)).trans ?_
  apply (C.step x).le
  intro u
  simp only [colour,mul_pow,B.sign_sq,B.alive_sq,mul_one,le_refl]

theorem affinity_range (y z : V) : 0 ≤ B.affinity y z ∧ B.affinity y z ≤ 1 := by
  refine ⟨C.a.nnE (fun x => sq_nonneg _), C.a.le ?_⟩
  intro x
  exact (B.signal_bound x y z).trans
    ((mul_le_of_le_one_right (B.alive_lo x y) (B.alive_hi x z)).trans (B.alive_hi x y))

theorem bias_averaged (x y : V) :
    (C.step x).J (fun u v => B.pair x u v y) =
      ((C.step x).E (fun u => B.colour x u y))^2 := (C.step x).expand_sq _

theorem bias_nonneg : 0 ≤ C.star B.bias := by
  apply C.a.nnE
  intro x
  change 0 ≤ (C.step x).J (fun u v => C.a.E (B.pair x u v))
  rw [← C.a.cross (C.step x) (fun y u v => B.pair x u v y)]
  exact C.a.nnE fun y => (B.bias_averaged x y).symm ▸ sq_nonneg _

end Screen

#print axioms Screen.pair_sq
#print axioms Screen.bias_hi
#print axioms Screen.affinity_range
#print axioms Screen.bias_nonneg
end Bounds934
