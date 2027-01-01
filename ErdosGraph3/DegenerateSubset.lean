import ErdosGraph3.DegenerateSmall
import ErdosGraph3.ChromaRamseyEdges
import Mathlib.Data.Nat.Sqrt

/-!
# Degeneracy of a small induced part

The order used in the embedding can be restricted to
the vertices still to be placed. Edges in the core
do not enter this estimate.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


theorem of_edges (p : (G.induce (A : Set V)).edgeSet.ncard ≤ t) :
    Degenerate G A (Nat.sqrt (2*t)) := by
  intro T i ne
  obtain ⟨x,hx,lo⟩ := exists_min_image T (deg G T) ne
  refine ⟨x,hx,Nat.le_sqrt'.mpr ?_⟩
  have u : #(G.induce (A : Set V)).edgeFinset =
      (G.induce (A : Set V)).edgeSet.ncard :=
    (G.induce (A : Set V)).edgeFinset_card.trans Nat.card_eq_fintype_card.symm
  calc
    _ = deg G T x * deg G T x := sq _
    _ ≤ #T * deg G T x := Nat.mul_le_mul_right _ (deg_lt G hx).le
    _ = ∑ _y ∈ T, deg G T x := by simp
    _ ≤ ∑ y ∈ T, deg G A y := sum_le_sum fun y hy =>
      (lo y hy).trans (deg_mono G i y)
    _ ≤ ∑ y ∈ A, deg G A y := sum_le_sum_of_subset i
    _ = 2 * #(G.induce (A : Set V)).edgeFinset := Bounds87.induced_sum G A
    _ ≤ _ := Nat.mul_le_mul_left 2 (u.le.trans p)

#print axioms of_edges
end Bounds545.Sparse
