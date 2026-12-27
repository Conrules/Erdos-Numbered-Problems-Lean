import ErdosGraph3.LineChain
import Mathlib.Tactic.Ring

/-!
# The support of a reversible walk density

Let S be the support indicator of a density that commutes with
the random walk, subject to the two-edge covering condition.
We use an upper bound S ≤ r K. Here s is the mean support, δ is
the mean deficit and q is the probability of two adjacent ones.

This setup follows the argument of C. Davis for Erdős #934,
github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-934-line-diameter/GAP.md.
The defaults are the two-step walk and r = 167/500, used in
LineThree. The stronger estimates use explicit parameters.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

abbrev p : ℝ := 167/500
theorem p_pos : 0 < p := by norm_num [p]

def gap (r : ℝ) := (3*r-1)/2

structure Density {V : Type*} [Fintype V] (C : Chain V) where
  K : V → V → ℝ
  rev : ∀ x y, K x y = K y x
  steady : ∀ x, C.a.E (K x) = 1
  commute : ∀ x y, C.move K x y = C.move K y x

def Chain.square {V : Type*} [Fintype V] (C : Chain V) : Density C :=
  ⟨C.K, C.K_sym, C.row_K, C.cube_sym⟩

structure Screen {V : Type*} [Fintype V] (C : Chain V)
    (r : ℝ := p) (W : Density C := C.square) where
  S : V → V → ℝ
  binary : ∀ x y, S x y = 0 ∨ S x y = 1
  sym : ∀ x y, S x y = S y x
  bound : ∀ x y, S x y ≤ r*W.K x y
  support : ∀ x y, S x y = 0 → W.K x y = 0
  cover : ∀ x u y v, 0 < C.w x u → 0 < C.w y v →
    1 ≤ S x y + S x v + S u y + S u v

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} {r : ℝ} {W : Density C} (B : Screen C r W)

def D (x y : V) := r*W.K x y - B.S x y
def L := C.move B.S
def F (x y : V) := 3*B.S x y-1
def err (x y : V) := 3*(B.L x y-(1-B.S x y)/2)
def size (x : V) := C.a.E (B.S x)
def loss (x : V) := C.a.E (B.D x)
def s := C.a.J B.S
def δ := C.a.J B.D
def q := C.a.J (fun x y => B.S x y * B.L x y)

theorem lo (x y : V) : 0 ≤ B.S x y := by
  rcases B.binary x y with h|h <;> norm_num [h]

theorem hi (x y : V) : B.S x y ≤ 1 := by rcases B.binary x y with h|h <;> norm_num [h]

theorem L_lo (x y : V) : 0 ≤ B.L x y := (C.step x).nnE fun u => B.lo u y

theorem L_hi (x y : V) : B.L x y ≤ 1 := (C.step x).le fun u => B.hi u y

theorem L_mean : C.a.J B.L = B.s := C.move_J B.S

theorem D_lo (x y : V) : 0 ≤ B.D x y := sub_nonneg.mpr (B.bound x y)

theorem D_sym (x y : V) : B.D x y = B.D y x := by
  rw [D,D,W.rev x y,B.sym x y]

theorem loss_eq (x : V) : B.loss x = r-B.size x := by
  change C.a.E (fun y => r*W.K x y-B.S x y) = r-C.a.E (B.S x)
  rw [Law.sub,Law.left,W.steady,mul_one]

theorem size_lo (x : V) : 0 ≤ B.size x := C.a.nnE (B.lo x)

theorem loss_lo (x : V) : 0 ≤ B.loss x := C.a.nnE (B.D_lo x)

theorem size_hi (x : V) : B.size x ≤ r := sub_nonneg.mp ((B.loss_eq x) ▸ B.loss_lo x)

theorem loss_hi (x : V) : B.loss x ≤ r := by
  rw [B.loss_eq]
  exact sub_le_self _ (B.size_lo x)

theorem mean_size : C.a.E B.size = B.s := rfl
theorem mean_loss : C.a.E B.loss = B.δ := rfl

theorem δ_eq : B.δ = r-B.s := by
  have eq := C.a.congr B.loss_eq
  rw [Law.sub,Law.const,B.mean_size,B.mean_loss] at eq
  exact eq

theorem δ_lo : 0 ≤ B.δ := C.a.jnn B.D_lo
theorem q_lo : 0 ≤ B.q := C.a.jnn fun x y => mul_nonneg (B.lo x y) (B.L_lo x y)

theorem move_K (x y : V) : B.L x y ≤ r * C.move W.K x y := by
  rw [L,Chain.move,Chain.move,← Law.left]
  exact (C.step x).mono fun z => B.bound z y

theorem move_F (x y : V) : C.move B.F x y = 3*B.L x y-1 := by
  simp only [Chain.move,F,Law.sub,Law.const,Law.left,L]

theorem err_eq (x y : V) : B.err x y = C.move B.F x y + B.F x y/2 := by
  rw [B.move_F,F,err]
  ring

end Screen

#print axioms Screen.δ_eq
#print axioms Screen.move_K
#print axioms Screen.err_eq
end Bounds934
