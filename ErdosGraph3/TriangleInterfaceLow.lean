import ErdosGraph3.TriangleInterfaceOut

/-!
# At most one label with outdegree two

If two labels have outdegree two and the first points to
the second, they force a path on three other labels. The
two complementary labels are not adjacent, contrary to the
matching property. Thus the relation has at least 14 arcs.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {R : V → V → Prop}
  {D A I J B : Finset V} {x y z a b c u v : V}

variable (h : Directions G D R)
include h

lemma Directions.low (p : #D = 5) (g : Limited G D 2) (q : Paired G D)
    (i : x ∈ D) (j : y ∈ D) (a : #(out R D x) ≤ 2) (b : #(out R D y) ≤ 2)
    (r : R x y) : False := by
  obtain ⟨z,k,s,t⟩ := h.common i j (h.ne r)
  have w := h.joined i a (outs.mpr ⟨j,r⟩) (outs.mpr ⟨k,s⟩) (h.ne t)
  obtain ⟨u,l,v,d⟩ := h.common j k (h.ne t)
  have e := h.joined j b (outs.mpr ⟨k,t⟩) (outs.mpr ⟨l,v⟩) (h.ne d)
  have n : x ≠ u := by
    intro eq
    subst u
    exact apart g i j k (h.double r v) (h.double s d) w
  obtain ⟨m,c,f⟩ := not_subset.mp (show ¬ D ⊆ {x,y,z,u} from fun b => by
    have l := card_le_card b
    have t : #({x,y,z,u} : Finset V) ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right card_le_two _)) _)
    omega)
  simp only [mem_insert,mem_singleton,not_or] at f
  have no : ¬G.Adj x m := by
    intro w
    have l : ({y,z} : Finset V) = out R D x := eq_of_subset_of_card_le
      (insert_subset (outs.mpr ⟨j,r⟩) (singleton_subset_iff.mpr (outs.mpr ⟨k,s⟩)))
      (by rwa [card_pair (h.ne t)])
    have b : m ∈ out R D x := outs.mpr ⟨c,h.edge w⟩
    rw [← l] at b
    exact f.2.1 ((mem_insert.mp b).resolve_right (mt mem_singleton.mp f.2.2.1))
  have z' := q i c ⟨Ne.symm f.1,no⟩
  apply h.ne v
  exact z' (mem_sdiff.mpr ⟨k,by simp [(h.ne s).symm,Ne.symm f.2.2.1]⟩)
    (mem_sdiff.mpr ⟨j,by simp [(h.ne r).symm,Ne.symm f.2.1]⟩)
    (mem_sdiff.mpr ⟨l,by simp [n.symm,Ne.symm f.2.2.2]⟩) w.symm e

theorem Directions.arcs (p : #D = 5) (g : Limited G D 2) (q : Paired G D) :
    14 ≤ ∑ x ∈ D, #(out R D x) := by
  have l : #(D.filter fun x => #(out R D x) ≤ 2) ≤ 1 := by
    refine card_le_one.mpr fun x i y j => ?_
    obtain ⟨u,a⟩ := mem_filter.mp i
    obtain ⟨v,b⟩ := mem_filter.mp j
    by_contra e
    rcases h.total u v e with w|w
    · exact h.low p g q u v a b w
    exact h.low p g q v u b a w
  have a : (∑ _ ∈ D, 3) ≤
      ∑ x ∈ D, (#(out R D x) + if #(out R D x) ≤ 2 then 1 else 0) := by
    refine sum_le_sum fun x i => ?_
    have t := h.min p i
    split <;> omega
  rw [sum_const,smul_eq_mul,p,sum_add_distrib,sum_boole,Nat.cast_id] at a
  omega

#print axioms Directions.low
#print axioms Directions.arcs
end Bounds544.Interface
