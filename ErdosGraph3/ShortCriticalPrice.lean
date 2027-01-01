import ErdosGraph3.ShortCriticalDeficit
import ErdosGraph3.ShortCriticalClique

/-!
# An edge threshold for each allowed clique deficit

For an allowed deficit r, a core too large for the
improved pairing estimate must have at least
binom(k+1,2) + (r+2)(2k−r−3)/2 edges. This converts
the numerical edge condition into a lower bound for
Erdős 87 without a hypothesis on the order.
-/

noncomputable section
namespace Bounds87.Short
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T U D A B : Finset V}
  {x y z : V} {k n t r s a b d : ℕ}

open Bounds545.Sparse
variable [Fintype V]

theorem gap_cost (h : ((k+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) (p : 3*(r+2) ≤ 2*k)
    (w : 2*G.edgeSet.ncard+(r+2)*(r+3) < 2*(k+1).choose 2+2*k*(r+2)) :
    k+1 ≤ G.cliqueNum + r := by
  obtain ⟨S,g⟩ := from_chromatic h
  apply deficit_one g.1
  by_contra! a
  have s := lower g (by omega : k+1+(r+2) ≤ #S) p
  have u := parts G S
  change 2*(k+1).choose 2+2*k*(r+2) ≤ 2*edges G S+(r+2)*(r+3) at s
  omega

theorem exact_shift (h : ((k+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) (p : 3*(r+2) ≤ 2*k)
    (w : 2*G.edgeSet.ncard+(r+2)*(r+3) < 2*(k+1).choose 2+2*k*(r+2)) :
    RamseyGaps.diag (k+1-r) ≤ diagonalGraphRamsey G :=
  clique_lower (Nat.sub_le_iff_le_add.mpr (gap_cost h p w))

theorem erdos_87_edge_threshold (h : ((k+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (p : 3*(r+2) ≤ 2*k)
    (w : 2*G.edgeSet.ncard+(r+2)*(r+3) < 2*(k+1).choose 2+2*k*(r+2)) :
    (23/576:ℝ)^r * RamseyGaps.diag (k+1) ≤ (diagonalGraphRamsey G:ℝ) := by
  have u := gap_cost h p w
  exact Bounds87.price (by omega) u

#print axioms gap_cost
#print axioms exact_shift
#print axioms erdos_87_edge_threshold
end Bounds87.Short
