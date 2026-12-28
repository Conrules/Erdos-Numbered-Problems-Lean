import ErdosGraph3.CubeOrbitCross
import ErdosGraph3.CubeDynamicBound

/-!
# Tracking a bounded statistic while a cut moves

At each position, average over permutations of the prefix. When
the prefix increases, the energy drop of the old average pays for
its change in mean absolute value. Updating the underlying raw
statistic only increases the concave potential used here.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] [Fintype V] {B C I : Finset V}
  {p q : Finset V → ℝ}

def UnitRange (p : Finset V → ℝ) := ∀ x, 0 ≤ p x ∧ p x ≤ 1

def phi (u : ℝ) := 2*u - u^2

def value (p : Finset V → ℝ) := (uniform V).E fun x => phi (p x)

def distance (p q : Finset V → ℝ) := (uniform V).E fun x => |p x - q x|

omit [LinearOrder V] [Fintype V] in
theorem phi_le (v : ℝ) : phi v ≤ 1 := by unfold phi; linarith only [sq_nonneg (v-1)]

omit [LinearOrder V] in
theorem value_le (p : Finset V → ℝ) : value p ≤ 1 := (uniform V).le fun _ => phi_le _

omit [LinearOrder V] in
theorem UnitRange.value_nn (h : UnitRange p) : 0 ≤ value p := by
  apply (uniform V).nnE
  intro x
  unfold phi
  nlinarith only [(h x).1,(h x).2]

omit [LinearOrder V] in
theorem value_mono (h : ∀ x, p x ≤ q x) (b : UnitRange q) : value p ≤ value q := by
  apply (uniform V).mono
  intro x
  unfold phi
  linarith only [mul_nonneg (sub_nonneg.mpr (h x))
    (show 0 ≤ 2 - q x - p x by linarith only [h x,(b x).2])]

theorem UnitRange.project (h : UnitRange p) (B : Finset V) : UnitRange (orbitMean B p) :=
  fun _ => ⟨orbit_nn (fun x => (h x).1) _ _, orbit_le (fun x => (h x).2) _ _⟩

theorem project_mono (h : ∀ x, p x ≤ q x) (B x : Finset V) :
    orbitMean B p x ≤ orbitMean B q x :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => h y) (by positivity)

theorem nested_square (u : B ⊆ C) (p : Finset V → ℝ) :
    (uniform V).E (fun x => orbitMean B p x * orbitMean C p x) =
    (uniform V).E (fun x => (orbitMean C p x)^2) := by
  have h := orbit_fixed C p
  have g : Fixed B (orbitMean C p) := fun x y r => h x y (r.mono u)
  simp only [sq]
  exact (orbit_inner p g).trans (orbit_inner p h).symm

theorem change_sq (u : B ⊆ C) (p : Finset V → ℝ) :
    distance (orbitMean B p) (orbitMean C p) ^ 2 ≤
      value (orbitMean C p) - value (orbitMean B p) := by
  refine ((uniform V).sq _).trans_eq ?_
  simp only [value,phi,sq_abs,sub_sq,(uniform V).sub,(uniform V).add,(uniform V).left,
    orbit_average,show ∀ x, 2 * orbitMean B p x * orbitMean C p x =
      2 * (orbitMean B p x * orbitMean C p x) from fun x => mul_assoc _ _ _,nested_square u]
  ring

theorem change_step (u : B ⊆ C) (h : ∀ x, p x ≤ q x) (a : UnitRange q) :
    distance (orbitMean B p) (orbitMean C p) ^ 2 ≤
      value (orbitMean C q) - value (orbitMean B p) :=
  (change_sq u p).trans (sub_le_sub (value_mono (project_mono h C) (a.project C)) le_rfl)


end Sweep

#print axioms Sweep.change_sq
#print axioms Sweep.change_step
end Bounds86
