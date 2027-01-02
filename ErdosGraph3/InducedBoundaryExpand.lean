import ErdosGraph3.InducedBoundaryOdd

/-!
# Expanding classes of edges

If the count of 3r classes is attained and none is even,
every class has exactly two odd endpoints. Incidences and weights
add over classes.
-/

noncomputable section
namespace Bounds614.Boundary
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {α β γ : Tag V} {I J' K' : Finset (Tag V)}

theorem total_ends (p : Pairs F) (t : Tight F r) :
    ∑ α ∈ signatures F, #(ends F α) ≤ 6*r := by
  have w := sum_le_sum (s:=signatures F) fun α _ => ends_count t α
  rw [sum_comm,sum_congr rfl (fun x _ => sum_inc F x)] at w
  exact w.trans (high_cost p t)

lemma at_capacity (p : Pairs F) (t : Tight F r)
    (b : ∀ α ∈ signatures F, ¬ Euler (part F α)) (v : #(signatures F) = 3*r)
    (i : α ∈ signatures F) : #(ends F α) = 2 := by
  have l (β) (j : β ∈ signatures F) : 2 ≤ #(ends F β) :=
    odd_nodes (p.sub part_sub) (b _ j)
  refine (l _ i).eq_or_lt.elim Eq.symm fun h => ?_
  have := sum_lt_sum l ⟨_,i,h⟩
  rw [sum_const,smul_eq_mul,v] at this
  have := total_ends p t
  omega

lemma partition (F : Finset (Finset V)) (I : Finset (Tag V)) :
    (I : Set (Tag V)).PairwiseDisjoint (part F) := by
  intro α _ β _ q
  exact Finset.disjoint_left.mpr fun _ i j =>
    q ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2)

def expand (F : Finset (Finset V)) (I : Finset (Tag V)) := I.biUnion (part F)

lemma expand_sub (F : Finset (Finset V)) (I : Finset (Tag V)) : expand F I ⊆ F := by
  intro e u
  obtain ⟨_,_,v⟩ := mem_biUnion.mp u
  exact part_sub v

lemma expand_ne (u : I ⊆ signatures F) (v : I.Nonempty) : (expand F I).Nonempty := by
  obtain ⟨α,i⟩ := v
  obtain ⟨e,j⟩ := populated (u i)
  exact ⟨e,mem_biUnion.mpr ⟨α,i,j⟩⟩

lemma expand_weight (z : V) (F : Finset (Finset V)) (I : Finset (Tag V)) :
    weight z (expand F I) = ∑ α ∈ I, weight z (part F α) := sum_biUnion (partition F I)

lemma expand_inc (F : Finset (Finset V)) (I : Finset (Tag V)) (x : V) :
    inc (expand F I) x = ∑ α ∈ I, inc (part F α) x := by
  simp only [inc,card_filter]
  exact sum_biUnion (partition F I)

#print axioms at_capacity
#print axioms expand_weight
#print axioms expand_inc
end Bounds614.Boundary
