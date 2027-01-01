import ErdosGraph3.LocalGirthBranch

/-!
# Counting disjoint branches

The radius allowed around a vertex need only satisfy 2r ≤ p.
Around an edge we use the extra vertex available for odd p.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

theorem siblings (s : Sparse G S p) (l : 2*(k+1) ≤ p)
    (j : x ∈ S) (a : G.Adj x y) (b : G.Adj x z) (e : y ≠ z) :
    Disjoint (branch G S k x y) (branch G S k x z) := by
  refine disjoint_left.mpr fun w i t => ?_
  obtain ⟨A,u,v,c,f,m,n⟩ := mem_branch.mp i
  obtain ⟨B,u',v',c',f',m',n'⟩ := mem_branch.mp t
  have g : (A ∩ B).Nonempty := ⟨w,mem_inter.mpr ⟨n,n'⟩⟩
  have d := card_pos.mpr g
  have r := card_union_add_card_inter A B
  exact e (s.unique (v.merge s v' u (by omega) g) (union_subset u u') (by omega)
    j (by simp [f,f']) (mem_union_left _ m) (mem_union_right _ m') a b)

theorem opposite (s : Sparse G S p) (l : 2*k+1 ≤ p)
    (e : G.Adj x y) :
    Disjoint (branch G S k x y) (branch G S k y x) := by
  refine disjoint_left.mpr fun w i t => ?_
  obtain ⟨A,u,v,c,f,m,n⟩ := mem_branch.mp i
  obtain ⟨B,u',v',c',f',m',n'⟩ := mem_branch.mp t
  exact disjoint_left.mp (s.cross v v' u u' (by omega) m m' f' f e.symm) n n'

theorem assemble (s : Sparse G S p) (l : 2*(k+1) ≤ p) (j : x ∈ S)
    (a : T ⊆ near G S x) (b : x ∈ U) (c : ∀ y ∈ T, branch G S k x y ⊆ U) :
    1 + (∑ y ∈ T, #(branch G S k x y)) ≤ #U := by
  have d : Set.PairwiseDisjoint (T : Set V) (branch G S k x) := by
    intro y i z h e
    exact siblings s l j (mem_near.mp (a i)).2 (mem_near.mp (a h)).2 e
  have f : x ∉ T.biUnion (branch G S k x) := by
    intro i
    obtain ⟨y,_,h⟩ := mem_biUnion.mp i
    exact branch_tail _ _ _ _ _ h
  have r := card_le_card (insert_subset b (biUnion_subset.mpr c))
  rwa [card_insert_of_notMem f,card_biUnion d,add_comm] at r
#print axioms siblings
#print axioms opposite
#print axioms assemble
end Bounds667.Growth
