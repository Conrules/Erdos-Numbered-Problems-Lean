import ErdosGraph3.ConfigSampleOne
import ErdosGraph3.ShadowComponentTransfer

/-!
# Erdős 1178: one inequality for all r,s and equality for three edges

The lower bound comes from simultaneous avoidance.
For s = 3 the upper bound follows from the zero
coefficient of the shadow method. The infimum uses the
exact vertex-set convention, as in Formal Conjectures.
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

open Bounds1178.Many Bounds1178.Components Bounds1178.Single
open scoped ENat

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

lemma configuration (u : Uniform H r) (a : Avoid H ((r-2)*s+3) s) : AvoidsK r s H := by
  rw [mul_comm (r-2)] at a
  exact ⟨fun _ p => u p,fun _ p => a p⟩

theorem quadratic (p : 3 ≤ s) (q : Bound r s c) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (ex n r ((r-2)*s+3) s:ℝ) ≤ (c+ε)*(n:ℝ)^2 := by
  filter_upwards [q u,eventually_ge_atTop ((r-2)*s+3)] with n y h
  obtain ⟨H,i,j,k⟩ := attained n r _ (by omega : 0 < s) h
  rw [← k]
  exact y H (configuration i j)

theorem vanishes_three (q : 3 ≤ r) : Vanishes r ((r-2)*3+3) 3 2 := by
  apply vanishes_iff.mpr
  intro ε u
  have v : Bound r 3 0 := by
    intro δ z
    simpa only [zero_add] using ruzsa_szemeredi q z
  simpa only [zero_add] using quadratic (le_refl 3) v u

theorem erdos_1178_lower (q : 3 ≤ r) (p : 3 ≤ s) :
    (↑((r-2)*s+3 : ℕ) : ℕ∞) ≤ threshold r 2 s := lower (by omega) (by omega)

theorem erdos_1178_three (q : 3 ≤ r) : threshold r 2 3 = (↑((r-2)*3+3 : ℕ) : ℕ∞) :=
  le_antisymm (at_most (vanishes_three q)) (erdos_1178_lower q (le_refl 3))

#print axioms configuration
#print axioms quadratic
#print axioms vanishes_three
#print axioms erdos_1178_lower
#print axioms erdos_1178_three
end Bounds1157.Sample
