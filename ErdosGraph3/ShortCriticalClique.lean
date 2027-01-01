import ErdosGraph3.ShortCriticalCurve

/-!
# An exact comparison with the clique on the lower side

If the chromatic number is at least n ≥ 6 and the edge
count is strictly below binom(n,2)+2n−4, the graph
contains K_n. Thus the full R(n,n) lower bound in
Erdős 87 holds throughout this range. The same result
lets us use the clique reductions in Erdős 545.
-/

noncomputable section
namespace Bounds87.Short
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T U D A B : Finset V}
  {x y z : V} {k n t r s a b d : ℕ}

open Bounds545.Sparse
variable [Fintype V]

lemma from_chromatic (h : ((k+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    ∃ S, Critical G S k := by
  have e : ¬ Paint G univ k := by
    intro z
    have v : k+1 ≤ k := by exact_mod_cast h.trans (paint_all z).chromaticNumber_le
    omega
  obtain ⟨S,_,a⟩ := Stable.critical_subset e
  exact ⟨S,a⟩

theorem clique (p : 5 ≤ k) (h : ((k+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (w : G.edgeSet.ncard+2 < (k+1).choose 2+2*k) :
    ∃ A, G.IsNClique (k+1) A := by
  obtain ⟨S,a⟩ := from_chromatic h
  have b := parts G S
  have l : #S < k+4 := by
    by_contra! t
    have := third a t p
    omega
  by_cases d : #S = k+3
  · rcases five a d (by omega) with ⟨A,_,e⟩|⟨_,e⟩
    · exact ⟨A,e⟩
    omega
  obtain ⟨A,_,z⟩ := short a.1 (by omega)
  exact ⟨A,z⟩

theorem almost (p : 5 ≤ k) (h : ((k+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (w : G.edgeSet.ncard+6 < (k+1).choose 2+3*k) : k ≤ G.cliqueNum := by
  obtain ⟨S,a⟩ := from_chromatic h
  have b := parts G S
  have l : #S < k+4 := by
    by_contra! t
    have := third a t p
    omega
  by_cases d : #S = k+3
  · rcases five a d (by omega) with ⟨A,_,e⟩|⟨⟨A,_,e⟩,_⟩
    · have := e.isClique.card_le_cliqueNum
      rw [e.card_eq] at this
      omega
    simpa only [e.card_eq] using e.isClique.card_le_cliqueNum
  obtain ⟨A,_,z⟩ := short a.1 (by omega)
  have := z.isClique.card_le_cliqueNum
  rw [z.card_eq] at this
  omega

theorem erdos_87_exact_bound (p : 6 ≤ n) (h : (n : ℕ∞) ≤ G.chromaticNumber)
    (w : G.edgeSet.ncard+4 < n.choose 2+2*n) :
    RamseyGaps.diag n ≤ diagonalGraphRamsey G := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one] at w ⊢
  obtain ⟨A,c⟩ := clique (by omega) h (by omega)
  exact clique_lower (c.card_eq ▸ c.isClique.card_le_cliqueNum)

#print axioms from_chromatic
#print axioms clique
#print axioms almost
#print axioms erdos_87_exact_bound
end Bounds87.Short
