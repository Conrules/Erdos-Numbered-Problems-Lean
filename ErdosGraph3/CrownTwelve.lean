import ErdosGraph3.CrownRecognition
import ErdosGraph3.CrownEight
import ErdosGraph3.CubeFibresLower

/-!
# Erdős 766. Quantitative growth from eleven to twelve

The selected fibres for the cube give a leading coefficient
above 0.732603. The alternative bound through seven vertices
has coefficient at least 3/4. Comparing with the sharp leading
coefficient √2/2 at eleven edges gives an eventual gap above
0.02549 n^(3/2).
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds567.Cube
open scoped ENat
open Filter Real
variable {n : ℕ} {c : ℝ}

lemma lead_small : Bounds576.lead < 3/4 := by
  rw [Bounds576.lead_eval]
  have r : √10 < 3163/1000 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]
  have p : 0 ≤ (40*√10-112)/27 := by
    nlinarith [sqrt_nonneg 10,sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]
  nlinarith [sq_sqrt p]

lemma min_bound (h : sufficientOrder 8 ≤ n) {t : ℝ}
    (a : t ≤ (minExtremalNumber n 7 10).toNat) (b : t ≤ extremalNumber n Q3) :
    t ≤ (minExtremalNumber n 8 12).toNat := by
  obtain ⟨J,_,f⟩ := minimum n (k := 8) (l := 12) (by decide)
  rw [← f,ENat.toNat_natCast]
  rcases compare_twelve h with u|u
  · obtain ⟨H,_,g⟩ := minimum n (k := 7) (l := 10) (by decide)
    rw [← g,ENat.toNat_natCast] at a
    rw [← g,← f] at u
    exact a.trans (Nat.cast_le.mpr (by exact_mod_cast u))
  rw [← f] at u
  exact b.trans (Nat.cast_le.mpr (by exact_mod_cast u))

theorem erdos_766_twelve_lower (h : c < Bounds576.lead) :
    ∀ᶠ n : ℕ in atTop, c*n*√(n:ℝ) ≤ (minExtremalNumber n 8 12).toNat := by
  filter_upwards [eventually_ge_atTop (sufficientOrder 8),
    Layers.erdos_766_ten_lower (h.trans lead_small),Bounds576.erdos_576_lower h] with n s a b
  exact min_bound s a b

theorem erdos_766_twelve_gap (h : c < Bounds576.lead-√2/2) :
    ∀ᶠ n : ℕ in atTop, ((minExtremalNumber n 8 11).toNat:ℝ) + c*n*√(n:ℝ) <
      (minExtremalNumber n 8 12).toNat := by
  obtain ⟨a,u,v⟩ := exists_between (show √2/2 < Bounds576.lead-c by linarith)
  filter_upwards [EdgeCube.cube_eventual u,
    erdos_766_twelve_lower (show a+c < Bounds576.lead by linarith)] with n g r
  have b := lt_of_le_of_lt (Nat.cast_le.mpr (EdgeCube.minimum_le_cube n)) g
  linarith only [b,r]

theorem numerical :
    ∀ᶠ n : ℕ in atTop, ((minExtremalNumber n 8 11).toNat:ℝ) + 2549/100000*n*√(n:ℝ) <
      (minExtremalNumber n 8 12).toNat := by
  apply erdos_766_twelve_gap
  have a : √2 < 141422/100000 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  linarith only [a,Bounds576.lead_lower]

#print axioms min_bound
#print axioms erdos_766_twelve_lower
#print axioms erdos_766_twelve_gap
#print axioms numerical
end Bounds766.Crown
