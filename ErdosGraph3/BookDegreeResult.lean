import ErdosGraph3.BookDegreeIndex

/-!
# Logarithmic Ramsey bounds towards Erdős 159

All logarithms are natural. The four-cycle bound has coefficient
1+ε. The biclique version is uniform in the other part size t+1.
For background on the logarithmic scale see arXiv:1201.2123.
The power saving in the original question is left open.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

open Bounds87 (graphRamsey)
open Filter
open scoped Topology
variable {k t m : ℕ} {ε : ℝ}

theorem all_bicliques (h : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      (graphRamsey (completeBipartiteGraph (Fin 2) (Fin (t+1))) (completeGraph (Fin k)):ℝ)
        ≤ t * ((1+ε) * ((k:ℝ) / log k)^2) := by
  filter_upwards [small h] with k v
  obtain ⟨l,q,a,b⟩ := v
  intro t p
  have w := (uniform_clique p q l a).trans (drop_lower p q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg t))
  exact_mod_cast w

theorem erdos159_log (h : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (graphRamsey (cycleGraph 4) (completeGraph (Fin k)):ℝ)
        ≤ (1+ε) * ((k:ℝ) / log k)^2 := by
  filter_upwards [small h] with k v
  obtain ⟨l,q,a,b⟩ := v
  have u := drop_lower le_rfl q
  rw [one_mul] at u
  have w := (four_cycle q l a).trans u
  exact (show (graphRamsey (cycleGraph 4) (completeGraph (Fin k)):ℝ) ≤ (index k:ℝ)^2 by
    exact_mod_cast w).trans b
#print axioms all_bicliques
#print axioms erdos159_log
end Bounds159.Weight
