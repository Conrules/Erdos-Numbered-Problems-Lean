import ErdosGraph3.LineLaw

/-!
# A reversible finite walk

The transition density is measured relative to the stationary
law. The two-step density is symmetric and has row average one.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

structure Chain (V : Type*) [Fintype V] where
  a : Law V
  w : V → V → ℝ
  nn : ∀ x y, 0 ≤ w x y
  sym : ∀ x y, w x y = w y x
  row : ∀ x, a.E (w x) = 1

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

def step (x : V) : Law V where
  mass y := C.a.mass y * C.w x y
  nn y := mul_nonneg (C.a.nn y) (C.nn x y)
  total := C.row x

def move (f : V → V → ℝ) (x y : V) := (C.step x).E (fun u => f u y)

def K := C.move C.w

theorem step_E (x : V) (f : V → ℝ) :
    (C.step x).E f = C.a.E (fun y => C.w x y * f y) := by
  simp only [Law.E,step,mul_assoc]

theorem edge_reverse (f : V → V → ℝ) :
    C.a.E (fun x => (C.step x).E (f x)) =
      C.a.E (fun x => (C.step x).E (fun y => f y x)) := by
  simp only [step_E]
  rw [C.a.commute C.a]
  exact C.a.congr fun x => C.a.congr fun y => by rw [C.sym y x]

theorem stationary (f : V → ℝ) : C.a.E (fun x => (C.step x).E f) = C.a.E f := by
  have h := C.edge_reverse (fun _ => f)
  simpa only [Law.const] using h

theorem self_adj (f g : V → ℝ) :
    C.a.E (fun x => f x * (C.step x).E g) =
      C.a.E (fun x => (C.step x).E f * g x) := by
  simpa only [Law.left,Law.right] using C.edge_reverse (fun x y => f x*g y)

theorem move_J (f : V → V → ℝ) : C.a.J (C.move f) = C.a.J f := by
  unfold Law.J move
  have eq (x : V) : C.a.E (fun y => (C.step x).E (fun u => f u y)) =
      (C.step x).E (fun u => C.a.E (f u)) :=
    C.a.commute _ (fun y u => f u y)
  simp_rw [eq]
  exact C.stationary _

theorem row_K (x : V) : C.a.E (C.K x) = 1 := by
  change C.a.E (fun y => (C.step x).E (fun u => C.w u y)) = 1
  rw [C.a.commute (C.step x)]
  simp only [C.row,Law.const]

theorem K_nn (x y : V) : 0 ≤ C.K x y :=
  (C.step x).nnE fun z => C.nn z y

theorem K_formula (x y : V) :
    C.K x y = C.a.E (fun z => C.w x z * C.w z y) :=
  C.step_E _ _

theorem K_sym (x y : V) : C.K x y = C.K y x := by
  rw [C.K_formula,C.K_formula]
  apply C.a.congr
  intro z
  rw [C.sym z y,C.sym z x,mul_comm]

theorem twice (x : V) (f : V → ℝ) :
    (C.step x).E (fun z => (C.step z).E f) =
      C.a.E (fun y => C.K x y*f y) := by
  simp only [step_E,K_formula,← Law.left,← Law.right]
  rw [C.a.commute C.a]
  exact C.a.congr fun _ => C.a.congr fun _ => (mul_assoc _ _ _).symm

theorem cube_sym (x y : V) : C.move C.K x y = C.move C.K y x := by
  change (C.step x).E (fun z => (C.step z).E (fun t => C.w t y)) =
    (C.step y).E (fun z => C.K z x)
  rw [C.twice,C.step_E]
  apply C.a.congr
  intro z
  rw [C.sym z y,C.K_sym z x,mul_comm]

end Chain

#print axioms Chain.stationary
#print axioms Chain.twice
#print axioms Chain.cube_sym
end Bounds934
