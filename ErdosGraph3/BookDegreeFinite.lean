import ErdosGraph3.BookDegreeEmbed

/-!
# Effective Ramsey bounds for a four-cycle or a biclique against a clique

The first two bounds use the exact finite recurrence. The other
two have an elementary logarithmic hypothesis which is uniform
in the size of the larger side of the biclique. These estimates
do not yield the power saving sought by Erdős 159.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

open Bounds87 (graphRamsey hit_upper)

theorem bipartite (p : 1 ≤ t) (q : 1 ≤ m) (u : (k:ℝ) < threshold t m) :
    graphRamsey (completeBipartiteGraph (Fin 2) (Fin (t+1))) (completeGraph (Fin (k+1))) ≤
      t*m^2 - m + 1 := by
  refine hit_upper fun C => or_iff_not_imp_left.mpr fun e => ?_
  exact large_clique (pair_of_biclique e) p q u

theorem cycle (q : 1 ≤ m) (u : (k:ℝ) < threshold 1 m) :
    graphRamsey (cycleGraph 4) (completeGraph (Fin (k+1))) ≤ m^2 - m + 1 := by
  rw [← one_mul (m^2)]
  refine hit_upper fun C => or_iff_not_imp_left.mpr fun e => ?_
  exact large_clique (pair_of_cycle e) le_rfl q u

theorem uniform_clique (p : 1 ≤ t) (q : 2 ≤ m) (l : 1 ≤ k)
    (u : (k:ℝ) ≤ m * log (((m:ℝ)+2)/4)) :
    graphRamsey (completeBipartiteGraph (Fin 2) (Fin (t+1))) (completeGraph (Fin k)) ≤
      t*m^2 - m + 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  apply bipartite p (by omega)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) (u.trans (cutoff p q))

theorem four_cycle (q : 2 ≤ m) (l : 1 ≤ k)
    (u : (k:ℝ) ≤ m * log (((m:ℝ)+2)/4)) :
    graphRamsey (cycleGraph 4) (completeGraph (Fin k)) ≤ m^2 - m + 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  apply cycle (by omega)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) (u.trans (cutoff le_rfl q))
#print axioms bipartite
#print axioms cycle
#print axioms uniform_clique
#print axioms four_cycle
end Bounds159.Weight
