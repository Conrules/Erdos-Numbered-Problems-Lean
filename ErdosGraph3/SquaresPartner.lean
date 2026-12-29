import ErdosGraph3.SquaresPattern

/-!
# Large codegrees around an edge

Call w a partner of x on xy if x and w are distinct
with at least four common neighbours including y. Every
square through xy must then contain w. A partner can occur
at either endpoint. When both endpoints have partners,
these must be the same vertex.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b c d : V}

variable [Fintype V]

def ns (G : SimpleGraph V) (x : V) := univ.filter (G.Adj x)

@[simp] lemma mem_ns : y ∈ ns G x ↔ G.Adj x y := by simp [ns]

def joint (G : SimpleGraph V) (x w : V) := ns G x ∩ ns G w

@[simp] lemma mem_joint : y ∈ joint G x w ↔ G.Adj x y ∧ G.Adj w y := by
  simp [joint]

lemma joint_comm (G : SimpleGraph V) (x w : V) : joint G x w = joint G w x :=
  inter_comm _ _

structure Partner (G : SimpleGraph V) [Fintype V] (x y w : V) : Prop where
  sep : x ≠ w
  xy : G.Adj x y
  wy : G.Adj w y
  many : 4 ≤ #(joint G x w)

def marked (G : SimpleGraph V) (x y : V) := ∃ w, Partner G x y w

def solo (G : SimpleGraph V) (x y : V) := marked G x y ∧ ¬ marked G y x

lemma Partner.move (p : Partner G x y w) (hz : z ∈ joint G x w) : Partner G x z w :=
  ⟨p.sep,(mem_joint.mp hz).1,(mem_joint.mp hz).2,p.many⟩

lemma Partner.flip (p : Partner G x y w) : Partner G w y x :=
  ⟨p.sep.symm,p.wy,p.xy,by rw [joint_comm]; exact p.many⟩

lemma Partner.pick (p : Partner G x y w) (a b : V) :
    ∃ z ∈ joint G x w, z ≠ y ∧ z ≠ a ∧ z ≠ b := by
  by_contra! h
  have sub : joint G x w ⊆ {y,a,b} := by
    intro z hz
    simp only [mem_insert,mem_singleton]
    grind
  have q := (card_le_card sub).trans (card_insert_le y {a,b})
  have t := card_insert_le a {b}
  have v := card_singleton b
  have := p.many
  omega

theorem Partner.fence (p : Partner G x y w) (h : Intersects G) (r : Arm G x y a b) :
    a = w ∨ b = w := by
  obtain ⟨z,u,s,t,l⟩ := p.pick a b
  obtain ⟨xz,wz⟩ := mem_joint.mp u
  have q : Arm G x y z w := ⟨xz,wz.symm,p.wy,s,p.sep.symm⟩
  rcases h p.xy r q with e|e|e|e
  · exact (t e.symm).elim
  · exact Or.inl e
  · exact (l e.symm).elim
  exact Or.inr e

theorem Partner.unique (p : Partner G x y w) (h : Intersects G) (q : Partner G x y u) :
    u = w := by
  obtain ⟨z,v,s,t,_⟩ := q.pick w w
  obtain ⟨xz,uz⟩ := mem_joint.mp v
  exact (p.fence h ⟨xz,uz.symm,q.wy,s,q.sep.symm⟩).resolve_left t

theorem Partner.opposite (p : Partner G x y w) (h : Intersects G) (q : Partner G y x u) :
    u = w := by
  obtain ⟨z,v,s,t,_⟩ := q.pick w w
  obtain ⟨yz,uz⟩ := mem_joint.mp v
  exact (p.fence h ⟨q.wy.symm,uz,yz.symm,q.sep.symm,s⟩).resolve_right t

lemma Partner.return_mate (p : Partner G x y w) (h : Intersects G) (q : marked G y x) :
    Partner G w x y := by
  obtain ⟨u,t⟩ := q
  obtain rfl := p.opposite h t
  exact t.flip

#print axioms Partner.fence
#print axioms Partner.unique
#print axioms Partner.opposite
#print axioms Partner.return_mate
end Bounds766.Squares
