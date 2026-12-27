import ErdosGraph3.LineIter

/-!
# Walk energies and even moments

Reversibility identifies the 2j-step quadratic form with the
energy after j steps. We will use both a tangent inequality and
a lower bound propagating a ratio of consecutive even moments.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

def dot (f g : V → ℝ) := C.a.E fun x => f x*g x
def energy (g : V → ℝ) := C.a.E fun x => g x ^ 2
def moment (n : ℕ) (g : V → ℝ) := C.dot g (C.go n g)
def ray (g : V → ℝ) := C.dot g (C.act g)

theorem dot_self (f : V → ℝ) : C.dot f f = C.energy f := by
  simp only [dot,energy,pow_two]

theorem swap (f g : V → ℝ) : C.dot f g = C.dot g f :=
  C.a.congr fun _ => mul_comm _ _

theorem reverse (f g : V → ℝ) : C.dot f (C.act g) = C.dot (C.act f) g :=
  C.self_adj f g

theorem reverse_go (n : ℕ) (f g : V → ℝ) :
    C.dot f (C.go n g) = C.dot (C.go n f) g := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [C.go_next,C.reverse,ih,C.go_act,C.go_next]

theorem energy_nn (f : V → ℝ) : 0 ≤ C.energy f := C.a.nnE fun _ => sq_nonneg _

theorem energy_le (f : V → ℝ) (n : ℕ) : C.energy (C.go n f) ≤ C.energy f :=
  C.contract n f

theorem energy_act (f : V → ℝ) : C.energy (C.act f) ≤ C.energy f :=
  C.contract 1 f

theorem even (j : ℕ) (g : V → ℝ) :
    C.moment (2*j) g = C.energy (C.go j g) := by
  rw [moment,two_mul,C.go_add,C.reverse_go,C.dot_self]

theorem ray_one (g : V → ℝ) : C.ray g = C.form C.w g :=
  (C.form_w g).symm

theorem energy_two (g : V → ℝ) : C.energy (C.act g) = C.form C.K g :=
  (C.form_K g).symm

theorem shifted (g : V → ℝ) (t : ℝ) :
    C.energy (fun x => C.act g x - t*g x) =
      C.energy (C.act g) - (2*t)*C.ray g + t^2*C.energy g := by
  unfold energy ray dot
  rw [← Law.left,← Law.sub,← Law.left,← Law.add]
  exact C.a.congr fun x => by ring

theorem ray_le (g : V → ℝ) : -C.energy g ≤ C.ray g ∧ C.ray g ≤ C.energy g := by
  have h (t : ℝ) := (C.energy_nn _).trans_eq (C.shifted g t)
  constructor <;> linarith only [h 1,h (-1),C.energy_act g]

end Chain

#print axioms Chain.reverse_go
#print axioms Chain.even
#print axioms Chain.shifted
#print axioms Chain.ray_le
end Bounds934
