import ErdosGraph3.StarCubicShift

/-!
# At least six defect components

The size obstruction forces at least six components. With
exactly six, the original graph is balanced six-partite with
four neighbours in every other part.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


def parts (G : SimpleGraph V) : Finset (Finset V) := univ.image (cell G)

lemma pairwise (G : SimpleGraph V) : (parts G : Set (Finset V)).PairwiseDisjoint id := by
  intro S a T b n
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  obtain ⟨y,_,rfl⟩ := mem_image.mp b
  apply Finset.disjoint_left.mpr
  intro i u v
  exact n ((same u).trans (same v).symm)

lemma cover (G : SimpleGraph V) : (parts G).biUnion id = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_biUnion.mpr ⟨cell G x,mem_image_of_mem _ (mem_univ _),self G x⟩

lemma count (G : SimpleGraph V) : ∑ S ∈ parts G, #S = Fintype.card V := by
  simpa only [cover,card_univ,id_eq] using (card_biUnion (pairwise G)).symm

variable (h : Near G 19 3)
include h

theorem sizes (S : Finset V) (u : S ∈ parts G) : 4 ≤ #S ∧ #S ≤ 64 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  refine ⟨?_,size_le h i⟩
  have w : #(block G i) = 4 := by
    rw [block,card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,h.missing]
  rw [← w]
  apply card_le_card
  intro j v
  rcases block_mem.mp v with rfl|e
  · exact self _ _
  exact in_cell.mpr e.reachable

theorem range_parts : 6 ≤ #(parts G) ∧ #(parts G) ≤ 96 := by
  have u := sum_le_sum (s := parts G) fun S t => (sizes h S t).2
  have v := sum_le_sum (s := parts G) fun S t => (sizes h S t).1
  rw [count G,h.size,sum_const,smul_eq_mul] at u v
  omega

theorem six (n : #(parts G) = 6) (i : V) :
    #(cell G i) = 64 ∧ ∀ j ∉ cell G i, hit G (cell G i) j = 4 := by
  suffices w : #(cell G i) = 64 from ⟨w, maximal h w⟩
  by_contra a
  have r : ∑ S ∈ parts G, #S < ∑ _ ∈ parts G, (64:ℕ) := by
    refine sum_lt_sum (fun S u => (sizes h S u).2) ?_
    exact ⟨cell G i,mem_image_of_mem _ (mem_univ _),lt_of_le_of_ne (size_le h i) a⟩
  rw [count G,h.size,sum_const,smul_eq_mul,n] at r
  omega
end Lift

#print axioms Lift.count
#print axioms Lift.sizes
#print axioms Lift.range_parts
#print axioms Lift.six
end Bounds552.Cubic
