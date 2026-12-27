import ErdosGraph3.LineMoment

/-!
# Second moments of row correlations

Apply the two-step inequality to every tensor of two columns.
Interchange the averages. This yields the lower bound for the
square of the row correlation, with the independent mean kept
separate from the diagonal and the one-step mean.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} {r : ℝ} {W : Density C} (B : Screen C r W)

def Z (x y : V) := C.a.E fun z => B.F x z * B.F y z
def tensor (z u x : V) := B.F x z * B.F x u

def M (H : V → V → ℝ) := C.a.J (fun x y => H x y * B.Z x y ^ 2)
def diagSq := C.a.E (fun x => B.Z x x ^ 2)
def independent := C.a.J (fun x y => B.Z x y ^ 2)

theorem F_sym (x y : V) : B.F x y = B.F y x := by rw [F,F,B.sym x y]

theorem Z_sym (x y : V) : B.Z x y = B.Z y x :=
  C.a.congr fun z => mul_comm (B.F x z) (B.F y z)

theorem tensor_mean (x y : V) : C.a.E (B.tensor x y) = B.Z x y :=
  C.a.congr fun z => by rw [tensor,B.F_sym z x,B.F_sym z y]

theorem diagonal_tensor :
    C.a.J (fun z u => C.a.E (fun x => B.tensor z u x ^ 2)) = B.diagSq := by
  rw [← C.a.through (fun x z u => B.tensor z u x ^2)]
  apply C.a.congr
  intro x
  unfold Z
  rw [← C.a.expand_sq]
  apply C.a.jcongr
  intro z u
  unfold tensor
  ring

theorem tensor_form (H : V → V → ℝ) :
    C.a.J (fun z u => C.form H (B.tensor z u)) = B.M H := by
  unfold Chain.form M
  rw [C.a.flip4]
  apply C.a.jcongr
  intro x y
  unfold Z
  rw [← C.a.expand_sq,← Law.jleft]
  apply C.a.jcongr
  intro z u
  unfold tensor
  ring

theorem moment_lower :
    (1/2)*B.M C.w - (1/16)*B.diagSq + (9/16)*B.independent ≤ B.M C.K := by
  have h := C.a.jmono fun z u => C.positive (B.tensor z u)
  simp_rw [B.tensor_mean] at h
  rw [Law.jadd,Law.jsub,Law.jleft,Law.jleft,Law.jleft,B.tensor_form,B.tensor_form,
    B.diagonal_tensor] at h
  exact h

end Screen

#print axioms Screen.tensor_form
#print axioms Screen.moment_lower
end Bounds934
