import ErdosGraph3.SquaresPartner
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting repeated endpoints at an unmarked edge

The internal pairs of all arms at xy form an intersecting
family. After choosing a reference arm, a first internal vertex
either belongs to the reference pair or lies in a small common
neighbourhood indexed by that pair. This costs at most eight
possibilities even in the presence of triangles.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b c d : V}

variable [Fintype V]

def back (G : SimpleGraph V) (x y u : V) :=
  if u ≠ x ∧ G.Adj u y then joint G x u else ∅

lemma back_small (xy : G.Adj x y) (m : ¬ marked G x y) (u : V) :
    #(back G x y u) ≤ 3 := by
  unfold back
  split
  next h =>
    by_contra! bad
    exact m ⟨u,h.1.symm,xy,h.2,bad⟩
  simp

lemma Arm.back_mem (r : Arm G x y a b) : a ∈ back G x y b := by
  rw [back,if_pos ⟨r.bx,r.right⟩]
  exact mem_joint.mpr ⟨r.left,r.middle.symm⟩

lemma unmarked_arm (h : Intersects G) (xy : G.Adj x y) (m : ¬ marked G x y) :
    #((ns G x).filter (fun z => ∃ w, Arm G x y z w)) ≤ 8 := by
  by_cases p : ∃ a b, Arm G x y a b
  · obtain ⟨a,b,r⟩ := p
    have sub : ((ns G x).filter fun z => ∃ w, Arm G x y z w) ⊆
        insert a (insert b (back G x y a ∪ back G x y b)) := by
      intro z hz
      obtain ⟨w,q⟩ := (mem_filter.mp hz).2
      simp only [mem_insert,mem_union]
      rcases h xy q r with e|e|e|e
      · exact .inl e
      · exact .inr (.inl e)
      · subst w; exact .inr (.inr (.inl q.back_mem))
      · subst w; exact .inr (.inr (.inr q.back_mem))
    have v := card_le_card sub
    have u := card_insert_le a (insert b (back G x y a ∪ back G x y b))
    have w := card_insert_le b (back G x y a ∪ back G x y b)
    have z := card_union_le (back G x y a) (back G x y b)
    have := back_small xy m a
    have := back_small xy m b
    omega
  have q (a : V) : ¬∃ b, Arm G x y a b := fun r => p ⟨a,r⟩
  simp [q]

lemma second_centre (x : V) (m : 2 ≤ #(joint G y z)) :
    ∃ u ∈ joint G y z, u ≠ x := by
  by_contra! t
  have sub : joint G y z ⊆ {x} := fun _ he => mem_singleton.mpr (t _ he)
  have := card_le_card sub
  rw [card_singleton] at this
  omega

lemma as_arm (xz : G.Adj x z) (yz : y ≠ z) (hy : u ∈ joint G y z) (ux : u ≠ x) :
    Arm G x y z u := by
  obtain ⟨yu,zu⟩ := mem_joint.mp hy
  exact ⟨xz,zu,yu.symm,yz.symm,ux⟩

#print axioms unmarked_arm
#print axioms second_centre
#print axioms as_arm
end Bounds766.Squares
