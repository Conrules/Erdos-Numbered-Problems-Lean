import ErdosGraph3.RainbowSquareDensity
import ErdosGraph3.RainbowSquareClean

/-!
# Erdős 810. A universal density bound

Fewer than 0.29165 n² edges are possible for all large n.
The proof does not assume properness, bipartiteness,
equal class sizes or any regularity of the graph. The
existence of a positive density is left open.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

open Filter

theorem erdos_810_upper :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      Rainbow G c → 20000 * G.edgeSet.ncard < 5833 * n^2 := by
  filter_upwards [latin_density,removal_size (show (0:ℝ) < 1/1000000 by norm_num)]
    with n d e
  intro G c r
  have s := d ((clean_rainbow r).latin (clean_proper G c)) univ univ
    (by simp) (by simp)
  rw [weight,cell_count] at s
  push_cast at s
  have h := bad_bound r (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at h
  have w : (G.edgeSet.ncard:ℝ) ≤ (clean G c).edgeSet.ncard + (#(bad G c):ℝ) := by
    exact_mod_cast clean_cost G c
  have u : 20000*(G.edgeSet.ncard:ℝ) < 5833*(n:ℝ)^2 := by
    linarith only [s,h,w,sq_nonneg (n:ℝ)]
  exact_mod_cast u

theorem below_seven_twentyfourths :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      Rainbow G c → 24 * G.edgeSet.ncard < 7 * n^2 := by
  filter_upwards [erdos_810_upper] with n h
  intro G c r
  have k := h G c r
  omega

theorem density_restriction {ε : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      ε*(n:ℝ)^2 ≤ (G.edgeSet.ncard:ℝ) ∧ Rainbow G c) : ε < 5833/20000 := by
  obtain ⟨n,⟨G,c,e,r⟩,t⟩ := (h.and_eventually erdos_810_upper).exists
  have f : 20000*(G.edgeSet.ncard:ℝ) < 5833*(n:ℝ)^2 := by exact_mod_cast t G c r
  by_contra! k
  linarith only [f,e,mul_le_mul_of_nonneg_right k (sq_nonneg (n:ℝ))]

#print axioms erdos_810_upper
#print axioms below_seven_twentyfourths
#print axioms density_restriction
end Bounds810
