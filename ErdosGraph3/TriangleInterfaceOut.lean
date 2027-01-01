import ErdosGraph3.TriangleInterfaceCommon

/-!
# Small outdegrees force an old edge

Each label has at least two out-neighbours among the five.
When there are two, they point to each other.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {R : V → V → Prop}
  {D A I J B : Finset V} {x y z a b c u v : V}

def out (R : V → V → Prop) (D : Finset V) (x : V) := D.filter (R x)

lemma outs : y ∈ out R D x ↔ y ∈ D ∧ R x y := mem_filter

variable (h : Directions G D R)
include h

lemma Directions.min (p : #D = 5) (i : x ∈ D) : 2 ≤ #(out R D x) := by
  obtain ⟨y,a⟩ := card_pos.mp (show 0 < #(D.erase x) by
    rw [card_erase_of_mem i,p];decide)
  obtain ⟨b,j⟩ := mem_erase.mp a
  obtain ⟨z,k,v,_⟩ := h.common i j b.symm
  obtain ⟨u,l,w,e⟩ := h.common i k (h.ne v)
  have t : ({z,u} : Finset V) ⊆ out R D x :=
    insert_subset (outs.mpr ⟨k,v⟩) (singleton_subset_iff.mpr (outs.mpr ⟨l,w⟩))
  simpa only [card_pair (h.ne e)] using card_le_card t

theorem Directions.joined (i : x ∈ D) (p : #(out R D x) ≤ 2)
    (a : y ∈ out R D x) (b : z ∈ out R D x) (u : y ≠ z) : G.Adj y z := by
  have t : ({y,z} : Finset V) = out R D x :=
    eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
      (by rwa [card_pair u])
  have f (l r) (w : l ∈ out R D x) (v : ({l,r} : Finset V) = out R D x) : R l r := by
    obtain ⟨j,k⟩ := outs.mp w
    obtain ⟨u,i,b,e⟩ := h.common i j (h.ne k)
    have g : u ∈ out R D x := outs.mpr ⟨i,b⟩
    rw [← v,mem_insert,mem_singleton] at g
    rwa [← g.resolve_left (h.ne e).symm]
  exact h.double (f _ _ a t) (f _ _ b ((pair_comm _ _).trans t))

#print axioms Directions.min
#print axioms Directions.joined
end Bounds544.Interface
