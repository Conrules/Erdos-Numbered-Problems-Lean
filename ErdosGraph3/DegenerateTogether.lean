import ErdosGraph3.DegenerateSeparate
import ErdosGraph3.DegenerateThreshold

/-!
# Combining rooted forests with sparse components

Take any n-vertex core. Attach fewer than n vertices with
at most one earlier neighbour each. Also allow arbitrary
disjoint components, subject to a separate size and
degeneracy budget. No acyclicity is imposed on those
components.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


open Bounds87
variable [Fintype V]

theorem together (p : 128 ≤ n) (w : #A = n) (g : Pattern G A B)
    (i : Separate G (A ∪ B)) (f : Degenerate G (A ∪ B)ᶜ d)
    (z : Fintype.card V < 2^s) (h : 2*cost s s d ≤ n) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n := by
  have y := pay p (show Fintype.card V + 1 ≤ 2^s from z) h
  have a : #(A ∪ B) ≤ 2*n := (card_union_le _ _).trans (by have := g.small; omega)
  have r : 0 < RamseyGaps.diag n := by omega
  let _w : Nonempty (Fin (RamseyGaps.diag n)) := ⟨⟨0,r⟩⟩
  apply hit_upper
  intro C
  let S : Finset (Fin (RamseyGaps.diag n)) := univ
  have b : #S = RamseyGaps.diag n := by simp [S]
  have u : price (Fintype.card V) d s + #(A ∪ B) ≤ #S := by omega
  by_contra t
  have e : Safe G C := not_or.mp t
  rcases alternatives (S := S) g g w.le w.le (by rw [w,b]; exact reserve_le p)
      (by rw [w,b];exact le_rfl) C with l|l
  · exact e.1 (finish i f e.2 z u l)
  exact e.2 (finish i f e.flip.2 z u l)

theorem separate_edges (p : 524288 ≤ n) (w : #A = n) (g : Pattern G A B)
    (i : Separate G (A ∪ B)) (z : Fintype.card V ≤ 3*n)
    (f : (G.induce (↑((A ∪ B)ᶜ) : Set V)).edgeSet.ncard ≤ n) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n :=
  together (by omega : 128 ≤ n) w g i (of_edges f)
    (z.trans_lt (bits_lt n)) (automatic p)

#print axioms together
#print axioms separate_edges
end Bounds545.Sparse
