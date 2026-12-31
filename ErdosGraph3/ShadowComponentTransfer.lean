import ErdosGraph3.ShadowComponentNegligible

/-!
# No loss in uniformity for k up to six

At k = 3 this proves the classical Ruzsa–Szemerédi
conclusion for all r ≥ 3. For k = 4, 5, 6 this transfers
the linear angle bound directly to arbitrary systems.
In small uniformity this need not be the best numerical
estimate. See Wu–Peng for the r = 3 comparison.
-/

noncomputable section
namespace Bounds1178.Components
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Single Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r m t : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}

theorem transfer {c : ℝ} (p : 3 ≤ r) (q : 3 ≤ k) (s : k ≤ 6)
    (v : LinearBound r k c) : Bound r k c := by
  intro ε u
  have y : 0 < ε/2 := by positivity
  filter_upwards [linearize p q s y,v y] with n i j
  intro H a
  obtain ⟨E,b,l,w⟩ := i H a
  have z : AvoidsK r k E := ⟨fun e m => a.1 e (b m),fun F t => a.2 F (t.trans b)⟩
  linarith only [w,j E z l]

theorem ruzsa_szemeredi (p : 3 ≤ r) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r 3 H →
      (#H:ℝ) ≤ ε*(n:ℝ)^2 := by
  have w : LinearBound r 3 0 := by
    intro δ b
    filter_upwards [three (show 1 ≤ r-2 by omega) b] with n v
    intro H a i
    rw [zero_add]
    exact v H i (to_sparse p a)
  simpa only [zero_add] using transfer p (le_refl 3) (by decide) w u

theorem up_to_six (p : 3 ≤ r) (q : 4 ≤ k) (s : k ≤ 6) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      (#H:ℝ) ≤ (Angles.density r k + ε)*(n:ℝ)^2 :=
  transfer p (by omega : 3 ≤ k) s (fun _ y => Angles.linear_upper p q y) u

#print axioms transfer
#print axioms ruzsa_szemeredi
#print axioms up_to_six
end Bounds1178.Components
