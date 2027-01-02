import ErdosGraph3.InducedNineJump

/-!
# Odd endpoints of a signature class

At a degree-two vertex every class has even incidence.
The odd endpoints therefore lie among at most 2r higher-degree vertices.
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
abbrev Tag (V : Type) := Set (Finset (Finset V))
variable {α β γ : Tag V} {I J' K' : Finset (Tag V)}

def border (J : Finset (Finset V)) := (nodes J).filter fun x => Odd (inc J x)

def ends (F : Finset (Finset V)) (α : Tag V) := border (part F α)

lemma mem_border : x ∈ border J ↔ Odd (inc J x) := by
  refine ⟨fun i => (mem_filter.mp i).2,fun i => mem_filter.mpr ⟨?_,i⟩⟩
  by_contra j
  rw [off j] at i
  exact Nat.not_even_iff_odd.mpr i Even.zero

lemma mem_ends : x ∈ ends F α ↔ Odd (inc (part F α) x) := mem_border

lemma ends_sub (t : Tight F r) (α : Tag V) : ends F α ⊆ high F := by
  intro x i
  have u := nodes_sub (show part F α ⊆ F from part_sub) (mem_filter.mp i).1
  have w := t.low x u
  refine mem_filter.mpr ⟨u,?_⟩
  by_contra! b
  exact Nat.not_even_iff_odd.mpr (mem_ends.mp i) (even_two_part (by omega : inc F x = 2) α)

lemma high_size (p : Pairs F) (t : Tight F r) : #(high F) ≤ 2*r := by
  have b := sum_le_sum (s:=high F) (f:=fun _ => 3) (g:=inc F)
    fun x i => (mem_filter.mp i).2
  rw [sum_const,smul_eq_mul] at b
  have := high_cost p t
  omega

lemma ends_count (t : Tight F r) (α : Tag V) :
    #(ends F α) ≤ ∑ x ∈ high F, inc (part F α) x := by
  have b : #(ends F α) ≤ ∑ x ∈ ends F α, inc (part F α) x := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun _ i => pos.mpr (mem_filter.mp i).1
  exact b.trans (sum_le_sum_of_subset_of_nonneg (ends_sub t α) (fun _ _ _ => Nat.zero_le _))

#print axioms mem_ends
#print axioms ends_sub
#print axioms high_size
#print axioms ends_count
end Bounds614.Boundary
