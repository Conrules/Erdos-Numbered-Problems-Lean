import ErdosGraph3.ShadowAngleFormula

/-!
# Erdős 1178: improving both leading coefficients

The angle estimate applies to linear families at
uniformity r and to arbitrary families at uniformity
r−⌊(k−1)/4⌋. In each case the gain is strict for k ≥ 5.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

open Trim

theorem linear_upper (q : 3 ≤ r) (p : 4 ≤ k) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H → IsLinear H →
      (#H:ℝ) ≤ (density r k + ε)*(n:ℝ)^2 := by
  filter_upwards [linear (show 1 ≤ r-2 by omega) (k-3) u] with n f
  intro H b l
  have a := to_sparse q b
  simp only [Nat.sub_add_cancel (by omega : 3 ≤ k)] at f
  rw [← density_eq q p]
  exact f H a (to_linear a.shape l)

theorem upper (p : 4 ≤ k) (q : loss k+3 ≤ r) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      (#H:ℝ) ≤ (density (↑(r-loss k : ℕ)) k + ε)*(n:ℝ)^2 := by
  have y : 0 < ε/2 := by positivity
  obtain ⟨N,l⟩ := exists_nat_gt (((↑(k-1 : ℕ):ℝ)^2) / (ε/2))
  filter_upwards [linear_upper (show 3 ≤ r-loss k by omega) p y,
    eventually_ge_atTop N] with n f m
  intro H s
  obtain ⟨J,g,b,c⟩ := Trim.reduce p (by omega : loss k+2 ≤ r) s
  rw [Fintype.card_fin] at c
  have a : (#H:ℝ) ≤ (#J:ℝ) + (n:ℝ) * (↑(k-1 : ℕ):ℝ)^2 := by exact_mod_cast c
  have t := (div_le_iff₀ y).mp (l.le.trans (Nat.cast_le.mpr m))
  linarith only [a,f J b g,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

#print axioms linear_upper
#print axioms upper
end Bounds1178.Angles
