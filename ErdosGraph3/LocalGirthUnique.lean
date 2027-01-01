import ErdosGraph3.LocalGirthJoin

/-!
# Two separation lemmas in a local forest

The first separates branches with the same root. The second
separates branches on opposite sides of a given edge.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

/-- Two neighbours of an outside vertex cannot be connected through
a sufficiently small set. -/
lemma Sparse.unique (s : Sparse G S p) (a : Spans G A)
    (u : A ⊆ S) (l : #A < p) (t : x ∈ S) (v : x ∉ A)
    (i : y ∈ A) (j : z ∈ A) (e : G.Adj x y) (f : G.Adj x z) : y = z := by
  by_contra h
  have w := remove G (mem_insert_self x A)
  rw [erase_insert v] at w
  have r := s (insert_subset t u) (insert_nonempty _ _) (by rw [card_insert_of_notMem v];omega)
  rw [card_insert_of_notMem v] at r
  have d : ({y,z} : Finset V) ⊆ near G (insert x A) x :=
    insert_subset (mem_near.mpr ⟨mem_insert_of_mem i,e⟩)
      (singleton_subset_iff.mpr (mem_near.mpr ⟨mem_insert_of_mem j,f⟩))
  have q := card_le_card d
  rw [card_pair h] at q
  unfold Spans at a
  unfold deg at w
  omega

/-- The two sides grown from opposite ends of an edge cannot meet
while the union would still be small. -/
lemma Sparse.cross (s : Sparse G S p) (a : Spans G A) (b : Spans G B)
    (u : A ⊆ S) (v : B ⊆ S) (l : #A + #B ≤ p+1)
    (i : x ∈ A) (j : y ∈ B) (r : x ∉ B) (t : y ∉ A) (e : G.Adj x y) :
    Disjoint A B := by
  refine disjoint_left.mpr fun z m n => ?_
  have w : (A ∩ B).Nonempty := ⟨z,mem_inter.mpr ⟨m,n⟩⟩
  have g := card_pos.mpr w
  have k := card_union_add_card_inter A B
  have q := card_pos.mpr (show B.Nonempty from ⟨y,j⟩)
  have d := a.join s b u (by omega) w
  have f := s (union_subset u v) ⟨x,mem_union_left _ i⟩ (by omega)
  have c : {x,y} ∉ edges G A ∪ edges G B := by
    intro h
    rcases mem_union.mp h with h|h
    · exact t (edge_subset h (by simp))
    exact r (edge_subset h (by simp))
  have h : insert {x,y} (edges G A ∪ edges G B) ⊆ edges G (A ∪ B) :=
    insert_subset (to_pair (mem_union_left _ i) (mem_union_right _ j) e) (edges_union G A B)
  have o := card_le_card h
  rw [card_insert_of_notMem c] at o
  omega
#print axioms Sparse.unique
#print axioms Sparse.cross
end Bounds667.Growth
