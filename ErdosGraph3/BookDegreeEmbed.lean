import ErdosGraph3.BookDegreeCutoff
import ErdosGraph3.BipartiteUpper
import ErdosGraph3.StarForm
import ErdosGraph3.ChromaRamseyBase

/-!
# Forcing the blue clique

Containment is ordinary subgraph containment. Use the copies
of a four-cycle and a biclique from Erdős 552 and 558.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

open Bounds558.Extremal (co biclique)
open Bounds87 (graphRamsey hit_upper)
variable [Fintype V] [DecidableRel G.Adj]

theorem pair_of_biclique (p : ¬ completeBipartiteGraph (Fin 2) (Fin (t+1)) ⊑ G) :
    Pair G t := by
  intro x y e
  exact Nat.le_of_not_lt (fun v => p (biclique G e v))

theorem pair_of_cycle (p : ¬ cycleGraph 4 ⊑ G) : Pair G 1 := by
  intro x y e
  apply card_le_one.mpr
  intro a i b j
  simp only [mem_inter,mem_neighborFinset] at i j
  exact Bounds552.thin_of_no_cycle p e i.1 i.2 j.1 j.2

lemma large_clique {G : SimpleGraph (Fin (size t m))} [DecidableRel G.Adj]
    (h : Pair G t) (p : 1 ≤ t) (q : 1 ≤ m) (u : (k:ℝ) < threshold t m) :
    completeGraph (Fin (k+1)) ⊑ Gᶜ := by
  by_contra e
  refine (h.threshold_bound ?_ p q).not_gt u
  rw [limited_iff]
  by_contra b
  rw [not_cliqueFree_iff_top_isContained] at b
  exact e b
#print axioms pair_of_biclique
#print axioms pair_of_cycle
#print axioms large_clique
end Bounds159.Weight
