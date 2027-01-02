import ErdosGraph3.InducedCyclesSignature

/-!
# Degree two preserves signatures

All incident edges are indistinguishable by even sets at a vertex of degree two.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

variable {s : Set (Finset (Finset V))}

lemma Row.all (a : Row F J) (w : inc F x = 2) (j : e ∈ J) (t : x ∈ e)
    (i : f ∈ F) (u : x ∈ f) : f ∈ J := by
  have b := touch j t
  obtain ⟨_,l⟩ := a.even x
  have h := eq_of_subset_of_card_le (filter_subset_filter (x ∈ ·) a.sub)
    (show inc F x ≤ inc J x by omega)
  have m : f ∈ F.filter (x ∈ ·) := mem_filter.mpr ⟨i,u⟩
  rw [←h] at m
  exact (mem_filter.mp m).1

lemma equal_sig (w : inc F x = 2) (j : e ∈ F) (t : x ∈ e)
    (i : f ∈ F) (u : x ∈ f) : sig F e = sig F f := by
  ext J
  exact ⟨fun ⟨a,b⟩ => ⟨a,a.all w b t i u⟩,fun ⟨a,b⟩ => ⟨a,a.all w b u j t⟩⟩

theorem even_two_part (w : inc F x = 2) (s : Set (Finset (Finset V))) :
    Even (inc (part F s) x) := by
  by_cases h : x ∈ nodes (part F s)
  · obtain ⟨e,i,t⟩ := mem_nodes.mp h
    obtain ⟨j,b⟩ := mem_filter.mp i
    have v : F.filter (x ∈ ·) ⊆ (part F s).filter (x ∈ ·) := by
      intro f r
      obtain ⟨l,u⟩ := mem_filter.mp r
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨l,(equal_sig w l u j t).trans b⟩,u⟩
    have a := (card_le_card v).antisymm (inc_sub part_sub x)
    change inc F x = inc (part F s) x at a
    rw [←a,w]
    exact even_two
  rw [off h]
  exact Even.zero

#print axioms equal_sig
#print axioms even_two_part
end Bounds614.Cycles
