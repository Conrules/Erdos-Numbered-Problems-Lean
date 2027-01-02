import ErdosGraph3.InducedSubdivisionTheta

/-!
# Exact intervals starting at 2k+1 and at the rounded half of 5k

The two-path construction gives a cycle on k vertices. The three-path
construction gives the next jump. Use the complementary upper bounds
and transfer to the original extremal problem.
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

theorem cycle_witness (p : 14 ≤ k) (l : 2*k+1 ≤ n) : Witness k n (target n k + 1) := by
  refine build (theta 2 k p) (theta_safe 2 p) 0 (by simp) ?_
  simp [total,Fin.sum_univ_succ,theta]
  omega

theorem theta_witness (p : 14 ≤ k) (l : 5*k ≤ 2*n) : Witness k n (target n k + 2) := by
  refine build (theta 3 k p) (theta_safe 3 p) 0 (by simp) ?_
  simp [total,Fin.sum_univ_succ,theta]
  omega

theorem cycle_exact (p : 3000 ≤ k) (l : 2*k+1 ≤ n) (u : 2*n < 5*k) :
    IsLeast (Orders n k) (n.choose 2 - (target n k + 1)) := by
  apply Assembly.minimal (cycle_witness (by omega) l)
  intro G h
  simpa using Cycles.second h p (by simpa)

theorem theta_exact (p : 3000 ≤ k) (l : 5*k ≤ 2*n) (u : n+1 < 3*k) :
    IsLeast (Orders n k) (n.choose 2 - (target n k + 2)) := by
  apply Assembly.minimal (theta_witness (by omega) l)
  intro G h
  simpa using Cycles.third h p (by simpa)

#print axioms cycle_witness
#print axioms theta_witness
#print axioms cycle_exact
#print axioms theta_exact
end Bounds614.Subdivision
