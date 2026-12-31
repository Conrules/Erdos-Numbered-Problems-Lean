import ErdosGraph3.ShadowCliqueDensity

/-!
# Erdős 1178: (4r−5,4)-free r-graphs have an O(r⁻⁴) coefficient

For every fixed r ≥ 3 we bound the number of edges by
((3r−5)/(2r²(r−1)²(r−2)) + o(1)) n². No linearity
assumption is needed. Our proof combines weak approximation
of the rows, a quadratic energy estimate on arbitrary row
sets, and positive semidefiniteness from the clique
decomposition. At r = 3 this recovers the Wu–Peng
coefficient of 1/18, https://doi.org/10.5281/zenodo.25067086.
For r ≥ 4 see also Gishboliner and Solymosi, arXiv:2606.25931,
Theorem 1.1. Their four-edge bound for linear systems
has coefficient 2/(r²(2r−3)). The o(n²) question remains.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

def leading (r : ℝ) := (3*r-5) / (2*r^2*(r-1)^2*(r-2))

lemma leading_eq {r : ℕ} (p : 3 ≤ r) : factor (r-2) = leading r := by
  rw [factor_eq (by omega : 1 ≤ r-2),Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat,
    sub_add_cancel,show (r:ℝ)-2+1 = r-1 by ring,leading]
  ring

theorem four_edges {r : ℕ} (p : 3 ≤ r) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), Avoids r H →
      (#H:ℝ) ≤ (leading r + ε)*(n:ℝ)^2 := by
  filter_upwards [density (show 1 ≤ r-2 by omega) u] with n a
  intro H b
  rw [← leading_eq p]
  exact a H (avoids_free p b)

theorem seven_four (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), Avoids 3 H →
      (#H:ℝ) ≤ (1/18 + ε)*(n:ℝ)^2 := by
  have a := four_edges (le_refl 3) u
  rw [show leading (3:ℕ) = 1/18 by norm_num [leading]] at a
  exact a

theorem eleven_four (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), Avoids 4 H →
      (#H:ℝ) ≤ (7/576 + ε)*(n:ℝ)^2 := by
  have a := four_edges (by decide : 3 ≤ 4) u
  rw [show leading (4:ℕ) = 7/576 by norm_num [leading]] at a
  exact a

theorem fifteen_four (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), Avoids 5 H →
      (#H:ℝ) ≤ (1/240 + ε)*(n:ℝ)^2 := by
  have a := four_edges (by decide : 3 ≤ 5) u
  rw [show leading (5:ℕ) = 1/240 by norm_num [leading]] at a
  exact a

#print axioms leading_eq
#print axioms four_edges
#print axioms seven_four
#print axioms eleven_four
#print axioms fifteen_four
end Bounds1178.Cliques
