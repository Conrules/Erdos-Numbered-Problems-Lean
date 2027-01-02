import ErdosGraph3.InducedSubdivisionTetrahedron

/-!
# Erdős 614 for all n up to 3k when k is large

The complement has a clique term, a term linear in the number of
exterior vertices, and a correction that jumps at 2k+1, ceil(5k/2),
and 3k−1. Natural subtraction also gives zero in the vacuous range.
We use the degree predicate of the Formal Conjectures statement.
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

/-- Amount beyond the clique and the pendant edges in the complement.
The last value is only asserted up to 3k here. -/
def bonus (n k : ℕ) : ℕ :=
  if n ≤ 2*k then 0 else if 2*n < 5*k then 1 else if n+1 < 3*k then 2 else 3

def answer (n k : ℕ) : ℕ := n.choose 2 - (target n k + bonus n k)

theorem witness (p : 24 ≤ k) (l : k+1 ≤ n) :
    Witness k n (target n k + bonus n k) := by
  unfold bonus
  split_ifs with a b c
  · exact Assembly.base l
  · exact cycle_witness (by omega) (by omega)
  · exact theta_witness (by omega) (by omega)
  · exact tetra_witness p (by omega)

theorem vacuous (h : n ≤ k+1) : IsLeast (Orders n k) 0 := by
  refine ⟨orders_iff.mpr ⟨⊤,?_,?_⟩,fun _ _ => Nat.zero_le _⟩
  · intro S i u _
    have e := card_le_card i
    rw [card_univ,Fintype.card_fin] at e
    omega
  rw [Assembly.full_edges,card_univ,Fintype.card_fin,zero_add]

/-- Erdős 614 on the full range n ≤ 3k, uniformly for k ≥ 3000. -/
theorem through_three (p : 3000 ≤ k) (u : n ≤ 3*k) :
    IsLeast (Orders n k) (answer n k) := by
  by_cases h : n ≤ k+1
  · have := Nat.choose_le_choose 2 h
    rw [answer,Nat.sub_eq_zero_of_le (by unfold target; omega)]
    exact vacuous h
  apply Assembly.minimal (witness (by omega) (by omega))
  intro G v
  simpa only [bonus,card_univ,Fintype.card_fin] using Cycles.bounds v p (by simpa)

/-- In the exact degree formulation, including the required number of vertices. -/
theorem erdos614_range (p : 3000 ≤ k) (u : n ≤ 3*k) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ S : Finset (Fin n), #S = k+2 → ∃ v : S, k ≤ (G.induce (S : Set (Fin n))).degree v}
      (answer n k) :=
  through_three p u

#print axioms witness
#print axioms vacuous
#print axioms through_three
#print axioms erdos614_range
end Bounds614.Subdivision
