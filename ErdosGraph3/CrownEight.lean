import ErdosGraph3.CrownAlternative
import ErdosGraph3.CubeMinusEdgeLimit
import ErdosGraph3.FourLayerLimit

/-!
# Erdős 766. The eleven-to-twelve step at order eight

The sharp coefficient √2/2 for the cube minus an edge
is below the lower coefficient 3/4 at seven vertices
and ten edges. Hence the deletion alternative suffices
for the strict comparison, without a sharp leading term
for the full cube.
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Filter Real
open scoped ENat Topology
variable {c : ℝ}

lemma separation :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n EdgeCube.cutCube : ℕ∞) <
      minExtremalNumber n 7 10 := by
  have a : √2/2 < 18/25 := by
    nlinarith [sqrt_nonneg 2,sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  filter_upwards [EdgeCube.cube_eventual a,
    Layers.erdos_766_ten_lower (show (18:ℝ)/25 < 3/4 by norm_num)] with n h g
  obtain ⟨H,_,e⟩ := minimum n (k := 7) (l := 10) (by decide)
  rw [← e,ENat.toNat_natCast] at g
  have r : extremalNumber n EdgeCube.cutCube < extremalNumber n H := by
    exact_mod_cast (h.trans_le g)
  rw [← e]
  exact_mod_cast r

theorem erdos_766_eleven_twelve :
    ∀ᶠ n : ℕ in atTop, minExtremalNumber n 8 11 < minExtremalNumber n 8 12 := by
  filter_upwards [separation,eventually_ge_atTop (sufficientOrder 8)] with n b hn
  exact strict (d := 3) (by decide) (by decide) (by decide) hn
    ((by_pattern n EdgeCube.cut_size).trans_lt b)

#print axioms separation
#print axioms erdos_766_eleven_twelve
end Bounds766.Crown
