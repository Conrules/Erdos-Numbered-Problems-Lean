import ErdosGraph3.MinusEdgeQuadratic

/-!
# Upper bounds for bipartite hosts

In a bipartite host all active pairs lie on one side.
The exceptional terms vanish. For two parts of size n
this recovers the leading constant 4/√7 in Shen's bound.
-/

noncomputable section
namespace Bounds766.Missing
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {a b c x y z : V}

variable [Fintype V] {p q : V × V} {S : Finset V}

variable {A B : Finset V}

lemma same_side (b : G.IsBipartiteWith A B) (hp : p ∈ active G) :
    (p.1 ∈ A ∧ p.2 ∈ A) ∨ (p.1 ∈ B ∧ p.2 ∈ B) := by
  obtain ⟨z,hz⟩ := card_pos.mp (mem_active.mp hp).2
  obtain ⟨u,v⟩ := in_row.mp hz
  rcases b.mem_of_adj u with ⟨a,t⟩|⟨a,t⟩
  · exact Or.inl ⟨a,b.mem_of_mem_adj' t v⟩
  exact Or.inr ⟨a,b.symm.mem_of_mem_adj' t v⟩

lemma no_direct (b : G.IsBipartiteWith A B) :
    ∑ p ∈ active G, direct G p = 0 := by
  refine sum_eq_zero fun p hp => if_neg ?_
  intro h
  rcases same_side b hp with ⟨u,v⟩|⟨u,v⟩
  · exact Set.disjoint_left.mp b.disjoint v (b.mem_of_mem_adj u h)
  exact Set.disjoint_left.mp b.disjoint (b.symm.mem_of_mem_adj u h) v

lemma few (b : G.IsBipartiteWith A B) :
    #(active G) + #A + #B ≤ (#A)^2+(#B)^2 := by
  have sub : active G ⊆ A.offDiag ∪ B.offDiag := by
    intro p hp
    exact mem_union.mpr ((same_side b hp).imp
      (fun ⟨u,v⟩ => mem_offDiag.mpr ⟨u,v,(mem_active.mp hp).1⟩)
      (fun ⟨u,v⟩ => mem_offDiag.mpr ⟨u,v,(mem_active.mp hp).1⟩))
  have w := (card_le_card sub).trans (card_union_le _ _)
  rw [offDiag_card,offDiag_card,← sq,← sq] at w
  have x : #A ≤ (#A)^2 := by nlinarith
  have y : #B ≤ (#B)^2 := by nlinarith
  omega

theorem bipartite_sq (h : hole.Free G) (b : G.IsBipartiteWith A B) :
    7*(∑ x, (D G x)^2) + 16*(#A+#B) ≤
      16*((#A)^2+(#B)^2)+14*G.edgeSet.ncard := by
  have v := sum_balance (avoid h)
  rw [no_direct b] at v
  linarith only [all_code G,v,few b]

theorem balanced {n : ℕ} (h : hole.Free G) (b : G.IsBipartiteWith A B)
    (a : #A = n) (c : #B = n) (v : Fintype.card V = 2*n) :
    7*G.edgeSet.ncard^2 + 16*n^2 ≤ 16*n^3+7*n*G.edgeSet.ncard := by
  have s := sq_sum_le_card_mul_sum_sq (s := univ) (f := D G)
  rw [total_degree,card_univ,Nat.cast_id,v,mul_pow] at s
  have t := bipartite_sq h b
  rw [a,c] at t
  linarith only [Nat.mul_le_mul_left n t,s]

#print axioms bipartite_sq
#print axioms balanced
end Bounds766.Missing
