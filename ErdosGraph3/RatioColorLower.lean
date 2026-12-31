import ErdosGraph3.RatioProductInverse
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# A lower bound for the largest chromatic to clique ratio

Use a graph minimizing the product. Each colour class has at most
as many vertices as a maximum independent set.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

def maxChromaticCliqueRatio (n : ℕ) : ℝ :=
  ⨆ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat:ℝ) / (G.cliqueNum:ℝ)

lemma below (G : SimpleGraph (Fin n)) :
    (G.chromaticNumber.toNat:ℝ) / G.cliqueNum ≤ maxChromaticCliqueRatio n :=
  le_ciSup (Set.finite_range (fun H : SimpleGraph (Fin n) =>
    (H.chromaticNumber.toNat:ℝ) / H.cliqueNum)).bddAbove G

lemma ratio_nn (n : ℕ) : 0 ≤ maxChromaticCliqueRatio n :=
  le_trans (by positivity) (below (⊥ : SimpleGraph (Fin n)))

lemma classes (G : SimpleGraph (Fin n)) :
    n ≤ G.chromaticNumber.toNat * Gᶜ.cliqueNum := by
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  let T := fun j => (univ : Finset (Fin n)).filter fun x => C x = j
  have q (j : Fin G.chromaticNumber.toNat) : #(T j) ≤ Gᶜ.cliqueNum := by
    apply IsClique.card_le_cliqueNum
    intro x i y l d
    exact ⟨d,fun h => C.valid h ((mem_filter.mp i).2.trans (mem_filter.mp l).2.symm)⟩
  have h : #(univ : Finset (Fin n)) = ∑ j, #(T j) :=
    card_eq_sum_card_fiberwise (f := fun x => C x) (fun _ _ => mem_univ _)
  have v := h.trans_le (sum_le_sum (s := univ) (fun j _ => q j))
  simpa using v

theorem lower (h : 0 < n) : (n:ℝ)/p n ≤ maxChromaticCliqueRatio n := by
  obtain ⟨G,e⟩ := attained n
  have i := num_pos G h
  have j := num_pos Gᶜ h
  refine le_trans ?_ (below G)
  rw [←e,Nat.cast_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  have w : (n:ℝ) ≤ G.chromaticNumber.toNat * (Gᶜ.cliqueNum:ℝ) := by
    exact_mod_cast classes G
  linarith only [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) G.cliqueNum)]
#print axioms below
#print axioms classes
#print axioms lower
end Bounds627
