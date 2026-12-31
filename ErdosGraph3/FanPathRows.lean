import ErdosGraph3.FanPathPattern

/-!
# Paths of large codegrees inside a neighbourhood

Regard a pair of neighbours of x as joined at level t
if it has at least t common neighbours in the whole graph.
At level eight or higher a path of three edges gives a fan.
In particular one end of each edge has degree at most two.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

def row (G : SimpleGraph V) (t : ℕ) (x y : V) : Finset V :=
  (ns G x).filter fun z => y ≠ z ∧ t ≤ #(joint G y z)

@[simp] lemma mem_row :
    z ∈ row G t x y ↔ G.Adj x z ∧ y ≠ z ∧ t ≤ #(joint G y z) := by
  simp [row]

lemma swap (xy : G.Adj x y) (r : z ∈ row G t x y) : y ∈ row G t x z := by
  obtain ⟨_,a,b⟩ := mem_row.mp r
  exact mem_row.mpr ⟨xy,a.symm,by rwa [joint_comm]⟩

lemma wing_left (r : a ∈ row G t x y) (f : a ∉ S) (h : #S < t) :
    ∃ b, Wing G x y a b S := by
  obtain ⟨xa,_,w⟩ := mem_row.mp r
  obtain ⟨b,u,v⟩ := exists_mem_notMem_of_card_lt_card (h.trans_le w)
  exact ⟨b,xa,(mem_joint.mp u).1,(mem_joint.mp u).2,f,v⟩

lemma wing_right (r : b ∈ row G t y x) (f : b ∉ S) (h : #S < t) :
    ∃ a, Wing G x y a b S := by
  obtain ⟨yb,_,w⟩ := mem_row.mp r
  obtain ⟨a,u,v⟩ := exists_mem_notMem_of_card_lt_card (h.trans_le w)
  exact ⟨a,(mem_joint.mp u).1,yb,(mem_joint.mp u).2.symm,v,f⟩

lemma bar_exists (xy : G.Adj x y) (r : z ∈ row G t x y) (h : #S < t) (hx : x ∈ S) :
    ∃ u, Bar G x y z u ∧ u ∉ S := by
  obtain ⟨xz,yz,w⟩ := mem_row.mp r
  obtain ⟨u,p,q⟩ := exists_mem_notMem_of_card_lt_card (h.trans_le w)
  exact ⟨u,⟨xy,xz,yz,ne_of_mem_of_not_mem hx q |>.symm,
    (mem_joint.mp p).1,(mem_joint.mp p).2⟩,q⟩

theorem heavy_path (h : 8 ≤ t) (xy : G.Adj x y) (r : z ∈ row G t x y)
    (ra : a ∈ row G t x y) (rc : c ∈ row G t x z)
    (az : a ≠ z) (cy : c ≠ y) (ca : c ≠ a) : fan ⊑ G := by
  obtain ⟨u,p,f⟩ := bar_exists xy r
    (show #({x,a,c} : Finset V) < t from card_le_three.trans_lt (by omega)) (by simp)
  simp only [mem_insert,mem_singleton,not_or] at f
  have a0 := mem_row.mp ra
  have c0 := mem_row.mp rc
  obtain ⟨b,l⟩ := wing_left ra (S := {c,x,y,z,u})
    (by simp only [mem_insert,mem_singleton,not_or]; exact
      ⟨ca.symm,a0.1.ne.symm,a0.2.1.symm,az,Ne.symm f.2.1⟩)
    (card_le_five.trans_lt (by omega))
  obtain ⟨d,q⟩ := wing_left rc (S := {a,b,x,y,z,u})
    (by
      have cb : c ≠ b := ne_of_mem_of_not_mem (by simp) l.freshB
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨ca,cb,c0.1.ne.symm,cy,c0.2.1.symm,Ne.symm f.2.2⟩)
    (card_le_six.trans_lt (by omega))
  exact copy p (l.weaken (subset_insert _ _)) q

theorem light_end (no : ¬fan ⊑ G) (h : 8 ≤ t) (xy : G.Adj x y)
    (r : z ∈ row G t x y) : #(row G t x y) ≤ 2 ∨ #(row G t x z) ≤ 2 := by
  by_contra! b
  obtain ⟨a,ra,az⟩ := exists_mem_notMem_of_card_lt_card
    (show #({z} : Finset V) < #(row G t x y) by rw [card_singleton]; omega)
  obtain ⟨c,rc,v⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y,a} : Finset V) < #(row G t x z) from card_le_two.trans_lt b.2)
  simp only [mem_insert,mem_singleton,not_or] at az v
  exact no (heavy_path h xy r ra rc az v.1 v.2)

#print axioms wing_left
#print axioms wing_right
#print axioms heavy_path
#print axioms light_end
end Bounds766.Fan
