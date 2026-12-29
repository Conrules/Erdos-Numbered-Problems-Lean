import ErdosGraph3.FanoLayout
import ErdosGraph3.FourLayerDiscriminant

/-!
# The seven-layer relation

For a point (i,x,y) and an allowed layer j each horizontal
coordinate determines one related point in j. For distinct
points of the same layer there is at most one common
related point in any layer. We retain loops in the relation.
-/

noncomputable section
namespace Bounds766.Fano
open Finset SimpleGraph
open scoped Classical

abbrev Pt (F : Type*) := Fin 7 × F × F

structure Link {F : Type*} [Field F] (L : Layout F) (a b : Pt F) : Prop where
  good : allow a.1 b.1
  law : (a.2.2+b.2.2)*(L.t a.1+L.t b.1) = (a.2.1-b.2.1)^2

variable {F : Type*} [Field F] {L : Layout F}
  {a b c u v w : Pt F}

lemma Link.symm (h : Link L a b) : Link L b a := by
  refine ⟨flip h.good,?_⟩
  rw [add_comm,add_comm (L.t _),sub_sq_comm]
  exact h.law

def graph (L : Layout F) : SimpleGraph (Pt F) where
  Adj a b := a ≠ b ∧ Link L a b
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma identify (p : Link L a u) (q : Link L a v)
    (t : u.1 = v.1) (x : u.2.1 = v.2.1) : u = v := by
  have h := q.law
  rw [← t,← x] at h
  exact Prod.ext t (Prod.ext x
    (add_left_cancel (mul_right_cancel₀ (L.den p.good) (p.law.trans h.symm))))

lemma diff_x (ne : a ≠ b) (e : a.1 = b.1) (p : Link L a u) (q : Link L b u) :
    a.2.1 ≠ b.2.1 := fun h => ne (identify p.symm q.symm e h)

def slope (a b : Pt F) := (a.2.2-b.2.2)/(a.2.1-b.2.1)

lemma slope_eq (ne : a ≠ b) (e : a.1 = b.1) (p : Link L a u) (q : Link L b u) :
    slope a b * (L.t a.1+L.t u.1) = a.2.1 + b.2.1 - 2*u.2.1 := by
  have h := q.law
  rw [← e] at h
  rw [slope,div_mul_eq_mul_div,div_eq_iff (sub_ne_zero.mpr (diff_x ne e p q))]
  linear_combination p.law - h

lemma one_per_layer (ne : a ≠ b) (e : a.1 = b.1)
    (p : Link L a u) (q : Link L b u) (r : Link L a v) (s : Link L b v)
    (t : u.1 = v.1) : u = v := by
  have h := slope_eq ne e p q
  rw [t] at h
  exact identify p r t (mul_left_cancel₀ L.two
    (sub_right_inj.mp (h.symm.trans (slope_eq ne e r s))))


#print axioms identify
#print axioms one_per_layer
end Bounds766.Fano
