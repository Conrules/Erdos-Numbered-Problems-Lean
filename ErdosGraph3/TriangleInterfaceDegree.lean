import ErdosGraph3.TriangleInterfaceLow
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Fourteen arcs require at least four old edges

Each pair carries at most one direction unless the pair
is an old edge. Sum the outdegrees and indegrees.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {R : V → V → Prop}
  {D A I J B : Finset V} {x y z a b c u v : V}

variable (h : Directions G D R)
include h

lemma Directions.incident (p : #D = 5) (i : x ∈ D) :
    #(out R D x) + #(D.filter (fun y => R y x)) ≤ 4 + #(near G D x) := by
  let B := D.filter (fun y => R y x)
  have u : out R D x ∪ B ⊆ D.erase x := by
    intro y j
    rcases mem_union.mp j with a|b
    · exact mem_erase.mpr ⟨(h.ne (outs.mp a).2).symm,(outs.mp a).1⟩
    exact mem_erase.mpr ⟨h.ne (mem_filter.mp b).2,(mem_filter.mp b).1⟩
  have b : out R D x ∩ B ⊆ near G D x := by
    intro y j
    obtain ⟨a,b⟩ := mem_inter.mp j
    exact mem_near.mpr ⟨(outs.mp a).1,h.double (outs.mp a).2 (mem_filter.mp b).2⟩
  have j := Nat.add_le_add (card_le_card u) (card_le_card b)
  rwa [card_union_add_card_inter,card_erase_of_mem i,p] at j

theorem Directions.degree (p : #D = 5) (g : Limited G D 2) (q : Paired G D) :
    8 ≤ ∑ x ∈ D, #(near G D x) := by
  have b : ∑ x ∈ D, #(out R D x) = ∑ x ∈ D, #(D.filter (fun y => R y x)) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have t := sum_le_sum fun _ i => h.incident p i
  rw [sum_add_distrib,sum_add_distrib,← b,sum_const,smul_eq_mul,p] at t
  have a := h.arcs p g q
  omega

#print axioms Directions.incident
#print axioms Directions.degree
end Bounds544.Interface
