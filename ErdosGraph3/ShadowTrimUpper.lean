import ErdosGraph3.ShadowTrimReduce

/-!
# An upper bound without any restriction on intersections

Let d = ⌊(k−1)/4⌋. For fixed k ≥ 4 and r ≥ d+3,
the bound has coefficient (k−3)C(r−d), where C(s)
is (3s−5)/(2s²(s−1)²(s−2)).
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

theorem upper (p : 4 ≤ k) (q : loss k+3 ≤ r) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      (#H:ℝ) ≤ (((k:ℝ)-3)*leading (↑(r-loss k : ℕ)) + ε)*(n:ℝ)^2 := by
  have y : 0 < ε/2 := by positivity
  obtain ⟨N,l⟩ := exists_nat_gt (((↑(k-1 : ℕ):ℝ)^2) / (ε/2))
  filter_upwards [linear_upper (show 3 ≤ r-loss k by omega) p y,
    eventually_ge_atTop N] with n f m
  intro H s
  obtain ⟨J,g,b,c⟩ := reduce p (by omega : loss k+2 ≤ r) s
  rw [Fintype.card_fin] at c
  have a : (#H:ℝ) ≤ (#J:ℝ) + (n:ℝ) * (↑(k-1 : ℕ):ℝ)^2 := by exact_mod_cast c
  have t := (div_le_iff₀ y).mp (l.le.trans (Nat.cast_le.mpr m))
  linarith only [a,f J b g,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

#print axioms upper
end Bounds1178.Trim
