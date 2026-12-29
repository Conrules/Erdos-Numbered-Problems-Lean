import ErdosGraph3.SixFieldSparse

/-!
# Every sufficiently full bipartite pattern contains K₂,₃

If a bipartite k-vertex graph misses K₂,₃, then on a side
facing at least three vertices at most one degree is full.
This yields at most ⌊(k−1)²/4⌋+1 edges for k ≥ 5.
In particular the upper limit is seven for k=6.
-/

noncomputable section
namespace Bounds766.FieldGraph
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W}
  {A B : Finset V} {n k l m a b : ℕ}

lemma Sparse.full (h : Sparse G) (A : Finset V) (hb : 3 ≤ #B) :
    #(A.filter (fun v => B ⊆ ns G v)) ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra u
  have t : B ⊆ joint G x y :=
    subset_inter (mem_filter.mp hx).2 (mem_filter.mp hy).2
  exact (Nat.not_le_of_lt hb) ((card_le_card t).trans (h u))

theorem Sparse.side (h : Sparse G) (p : G.IsBipartiteWith A B) (hb : 3 ≤ #B) :
    G.edgeSet.ncard ≤ #A * (#B-1)+1 := by
  have d : ∑ x ∈ A, D G x = G.edgeSet.ncard := by
    simp_rw [degree_eq,isBipartiteWith_sum_degrees_eq_card_edges p]
    rw [← Set.ncard_coe_finset,coe_edgeFinset]
  rw [← d]
  have t (x : V) (hx : x ∈ A) :
      D G x ≤ #B-1 + if B ⊆ ns G x then 1 else 0 := by
    have sub : ns G x ⊆ B := fun _ hy =>
      isBipartiteWith_neighborSet_subset p hx (mem_ns.mp hy)
    unfold D
    split
    · have := card_le_card sub
      omega
    next r =>
      have := card_lt_card (show ns G x ⊂ B from ⟨sub,r⟩)
      omega
  refine (sum_le_sum t).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add_left (h.full A hb) _

theorem Sparse.bipartite_bound (h : Sparse G) (p : G.IsBipartite) (hk : 5 ≤ Fintype.card V) :
    G.edgeSet.ncard ≤ (Fintype.card V - 1)^2 / 4 + 1 := by
  obtain ⟨A,t⟩ := bipartition p
  have e := card_add_card_compl A
  by_cases a : 3 ≤ #(Aᶜ)
  · refine (h.side t a).trans (Nat.add_le_add_right ?_ 1)
    have u := product_bound #A (#(Aᶜ)-1)
    rwa [show #A + (#(Aᶜ)-1) = Fintype.card V - 1 by omega] at u
  refine (h.side t.symm (by omega)).trans (Nat.add_le_add_right ?_ 1)
  have u := product_bound #(Aᶜ) (#A-1)
  rwa [show #(Aᶜ) + (#A-1) = Fintype.card V - 1 by omega] at u

lemma bipartite_of_fit {J : SimpleGraph (Fin k)} (p : extremalNumber n J < n^2/4) :
    J.IsBipartite := by
  obtain ⟨S,t⟩ := contained_in_cut p
  obtain ⟨u,v⟩ := across_bipartite S
  exact (show J.IsBipartiteWith S (Sᶜ : Finset (Fin k)) from
    ⟨u,fun _ _ e => v (t e)⟩).isBipartite

open scoped ENat

theorem lower_pattern (hk : 5 ≤ k) (hl : (k-1)^2/4 + 1 < l)
    (v : m ≤ n^2/4) (t : ∃ J : SimpleGraph (Fin n), Sparse J ∧ m ≤ J.edgeSet.ncard) :
    (m:ℕ∞) ≤ minExtremalNumber n k l := by
  obtain ⟨J,h,e⟩ := t
  apply all_patterns
  intro P p
  by_contra! bad
  have s : P.Free J := by
    intro c
    have q := (h.of_copy c).bipartite_bound (bipartite_of_fit (bad.trans_le v))
      (by simpa using hk)
    rw [Fintype.card_fin,p] at q
    omega
  exact (not_le.mpr bad) (e.trans (free_le s))

#print axioms Sparse.bipartite_bound
#print axioms lower_pattern
end Bounds766.FieldGraph
