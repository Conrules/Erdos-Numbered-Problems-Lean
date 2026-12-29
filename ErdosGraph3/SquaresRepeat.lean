import ErdosGraph3.SquaresRows

/-!
# Separating doubly marked edges

A repeated pair of endpoints y,z at centre x should have
exactly two common neighbours and a single mark at x on xy.
There are at most eight exceptions per row after putting
the double marks into a separate relation. In this relation
every column has at most one entry.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b c d : V}

variable [Fintype V]

def exceptionAt (G : SimpleGraph V) (x y z : V) : Prop :=
  y ≠ z ∧ 2 ≤ #(joint G y z) ∧ ¬ (solo G x y ∧ #(joint G y z) = 2)

def doubleAt (G : SimpleGraph V) (x y z : V) : Prop :=
  marked G y x ∧ ∃ w, Partner G x y w ∧ z ∈ joint G x w

lemma Partner.pin (p : Partner G x y w) (h : Intersects G) (xz : G.Adj x z)
    (yz : y ≠ z) (zw : z ≠ w) : joint G y z ⊆ {x,w} := by
  intro u hu
  by_cases ux : u = x
  · exact mem_insert.mpr (.inl ux)
  have t := p.fence h (as_arm xz yz hu ux)
  exact mem_insert.mpr (.inr (mem_singleton.mpr (t.resolve_left zw)))

theorem Partner.single_exception (p : Partner G x y w) (h : Intersects G)
    (xz : G.Adj x z) (b : exceptionAt G x y z) (d : ¬ doubleAt G x y z) :
    z = w := by
  by_contra zw
  obtain ⟨yz,m,r⟩ := b
  have sub := p.pin h xz yz zw
  obtain ⟨u,t,ux⟩ := second_centre x m
  have uw := mem_singleton.mp ((mem_insert.mp (sub t)).resolve_left ux)
  subst u
  have mark : solo G x y :=
    ⟨⟨w,p⟩,fun e => d ⟨e,w,p,mem_joint.mpr ⟨xz,(mem_joint.mp t).2.symm⟩⟩⟩
  have v := (card_le_card sub).trans (card_insert_le x {w})
  rw [card_singleton] at v
  exact r ⟨mark,by omega⟩

theorem exception_row (h : Intersects G) (xy : G.Adj x y) :
    #((ns G x).filter (fun z => exceptionAt G x y z ∧ ¬doubleAt G x y z)) ≤ 8 := by
  by_cases m : marked G x y
  · obtain ⟨w,p⟩ := m
    refine (card_le_card (t := {w}) ?_).trans (by simp)
    intro z hz
    obtain ⟨s,b,d⟩ := mem_filter.mp hz
    exact mem_singleton.mpr (p.single_exception h (mem_ns.mp s) b d)
  refine (card_le_card ?_).trans (unmarked_arm h xy m)
  intro z hz
  obtain ⟨s,⟨yz,t,_⟩,_⟩ := mem_filter.mp hz
  obtain ⟨u,w,v⟩ := second_centre x t
  exact mem_filter.mpr ⟨s,u,as_arm (mem_ns.mp s) yz w v⟩

theorem double_column (h : Intersects G) (x z : V) :
    #((ns G x).filter (fun y => doubleAt G x y z)) ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨u,w,p,t⟩ := (mem_filter.mp ha).2
  obtain ⟨v,w',q,s⟩ := (mem_filter.mp hb).2
  obtain rfl := (p.move t).unique h (q.move s)
  exact (q.return_mate h v).unique h (p.return_mate h u)

#print axioms Partner.pin
#print axioms exception_row
#print axioms double_column
end Bounds766.Squares
