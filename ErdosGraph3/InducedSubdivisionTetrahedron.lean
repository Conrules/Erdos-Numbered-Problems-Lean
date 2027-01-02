import ErdosGraph3.InducedSubdivisionColors

/-!
# The third jump at 3k−1

A subdivision of the complete graph on four vertices has exactly 2k−2 vertices.
Its short cycles have length k. All larger supported sets are too large.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

theorem tetra_safe (p : 24 ≤ k) : Safe (tetra k p) k := by
  intro A P h e b t q
  have u := three_branches h e b
  by_cases j : #P = 3
  · have g := three_colors h (by omega) j
    omega
  have a := many_paths (tetra k p) (by omega : 4 ≤ #P)
    (fun x _ => lower4 k (color4 x)) q
  omega

theorem tetra_witness (p : 24 ≤ k) (l : 3*k ≤ n+1) :
    Witness k n (target n k + 3) := by
  refine build (tetra k p) (tetra_safe p) 0 (by simp) ?_
  rw [all_edges]
  simp only [Fintype.card_fin]
  omega

theorem tetra_exact (p : 3000 ≤ k) (l : 3*k ≤ n+1) (u : n ≤ 3*k) :
    IsLeast (Orders n k) (n.choose 2 - (target n k + 3)) := by
  apply Assembly.minimal (tetra_witness (by omega) l)
  intro G h
  simpa using Cycles.fourth h p (by simpa)

#print axioms tetra_safe
#print axioms tetra_witness
#print axioms tetra_exact
end Bounds614.Subdivision
