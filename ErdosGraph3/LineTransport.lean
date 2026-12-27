import ErdosGraph3.LineEnergy
import ErdosGraph3.LineDensity

/-!
# Applying a power of the walk in one variable

These identities keep track of the measure after an additional
number of steps, without a pointwise lower bound on its support.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

def carry (i : ℕ) (H : V → V → ℝ) (x y : V) :=
  C.go i (fun z => H z y) x

theorem carry_zero (H : V → V → ℝ) : C.carry 0 H = H := by
  funext x y
  rfl

theorem carry_next (i : ℕ) (H : V → V → ℝ) :
    C.carry (i+1) H = C.move (C.carry i H) := by
  funext x y
  rfl

theorem carry_more (i : ℕ) (H : V → V → ℝ) :
    C.carry (i+1) H = C.carry i (C.move H) := by
  funext x y
  unfold carry
  rw [C.go_next,← C.go_act]
  rfl

theorem carry_mean (i : ℕ) (H : V → V → ℝ) : C.a.J (C.carry i H) = C.a.J H := by
  induction i with
  | zero => rw [C.carry_zero]
  | succ i ih => rw [C.carry_next,C.move_J,ih]

theorem carry_square (i : ℕ) (H : V → V → ℝ) :
    C.a.J (fun x y => C.carry i H x y ^ 2) ≤ C.a.J (fun x y => H x y ^ 2) := by
  rw [C.a.jswap,C.a.jswap (fun x y => H x y ^ 2)]
  exact C.a.mono fun y => C.contract i (fun x => H x y)

theorem carry_nn {H : V → V → ℝ} (h : ∀ x y, 0 ≤ H x y)
    (i : ℕ) (x y : V) : 0 ≤ C.carry i H x y :=
  (C.go_const i 0 x).symm.le.trans (C.go_le (fun z => h z y) i x)

theorem carry_hi {H : V → V → ℝ} {t : ℝ} (h : ∀ x y, H x y ≤ t)
    (i : ℕ) (x y : V) : C.carry i H x y ≤ t :=
  (C.go_le (fun z => h z y) i x).trans_eq (C.go_const i t x)

theorem carry_go {k : ℕ} {W : Density C} (hw : W.Realizes k)
    (i : ℕ) (g : V → ℝ) (x : V) :
    C.go (k+i) g x = C.a.E fun y => C.carry i W.K x y*g y := by
  induction i generalizing x with
  | zero => rw [C.carry_zero,Nat.add_zero]; exact hw g x
  | succ i ih =>
    rw [← Nat.add_assoc,C.go_next,act,(C.step x).congr ih]
    rw [(C.step x).commute C.a]
    exact C.a.congr fun y => (C.step x).right _ _

theorem carry_form {k : ℕ} {W : Density C} (hw : W.Realizes k)
    (i : ℕ) (g : V → ℝ) :
    C.moment (k+i) g = C.form (C.carry i W.K) g := by
  unfold moment dot form Law.J
  apply C.a.congr
  intro x
  rw [C.carry_go hw,← Law.left]
  exact C.a.congr fun _ => mul_left_comm _ _ _

end Chain

#print axioms Chain.carry_square
#print axioms Chain.carry_go
#print axioms Chain.carry_form
end Bounds934
