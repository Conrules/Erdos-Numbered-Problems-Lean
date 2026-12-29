import ErdosGraph3.FanoLines

/-!
# Cross-layer codegrees are at most two

As in the four-layer construction, completion of the square
separates the discriminant into a fixed scalar and a layer
factor. The nonsquare test excludes simultaneous nonzero
roots in the two possible layers.
-/

noncomputable section
namespace Bounds766.Fano
open Finset SimpleGraph
open scoped Classical

variable {F : Type*} [Field F] {L : Layout F}
  {a b c u v w : Pt F}

def disc (L : Layout F) (a b : Pt F) :=
  (L.t b.1-L.t a.1)*(a.2.2-b.2.2)+(a.2.1-b.2.1)^2

def factor (L : Layout F) (a b u : Pt F) :=
  (L.t a.1+L.t u.1)*(L.t b.1+L.t u.1)

def root (L : Layout F) (a b u : Pt F) :=
  (L.t b.1+L.t u.1)*(a.2.1-u.2.1)-(L.t a.1+L.t u.1)*(b.2.1-u.2.1)

lemma equation (p : Link L a u) (q : Link L b u) :
    root L a b u ^ 2 = factor L a b u * disc L a b := by
  have h := Layers.quadratic p.law q.law
  rw [add_sub_add_right_eq_sub] at h
  exact h

lemma identify_root (e : a.1 ≠ b.1) (p : Link L a u) (r : Link L a v)
    (t : u.1 = v.1) (eq : root L a b u = root L a b v) : u = v := by
  apply identify p r t
  unfold root at eq
  rw [t] at eq
  apply mul_left_cancel₀ (sub_ne_zero.mpr (L.one.ne e))
  linear_combination eq

lemma single_layer (e : a.1 ≠ b.1) (p : Link L a u) (q : Link L b u)
    (r : Link L a v) (s : Link L b v) (h : disc L a b ≠ 0) : u.1 = v.1 := by
  obtain ⟨k,l,c,ns⟩ := L.separated e
  have sq := Layers.scaled_product (equation p q) (equation r s) h
  unfold factor at sq
  rcases c _ p.good q.good with x|x <;> rcases c _ r.good s.good with y|y
  · exact x.trans y.symm
  · rw [x,y] at sq
    exact (ns sq).elim
  · rw [x,y,mul_comm] at sq
    exact (ns sq).elim
  exact x.trans y.symm

lemma singular (e : a.1 ≠ b.1) (h : disc L a b = 0)
    (p : Link L a u) (q : Link L b u) (r : Link L a v) (s : Link L b v)
    (t : u.1 = v.1) : u = v := by
  have g := equation p q
  have f := equation r s
  rw [h,mul_zero,sq_eq_zero_iff] at g f
  exact identify_root e p r t (g.trans f.symm)

lemma roots_differ (e : a.1 ≠ b.1) (h : disc L a b ≠ 0)
    (p : Link L a u) (q : Link L b u) (r : Link L a v) (s : Link L b v)
    (ne : u ≠ v) : root L a b u = -root L a b v := by
  have l := single_layer e p q r s h
  have z : root L a b u ^ 2 = root L a b v ^ 2 := by
    rw [equation p q,equation r s,factor,factor,l]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp z).resolve_left
    (fun h => ne (identify_root e p r l h))

theorem mixed (e : a.1 ≠ b.1)
    (p : Link L a u) (q : Link L b u) (r : Link L a v) (s : Link L b v)
    (t : Link L a w) (x : Link L b w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : False := by
  by_cases h : disc L a b = 0
  · obtain ⟨k,l,c,_⟩ := L.separated e
    have i := c _ p.good q.good
    have j := c _ r.good s.good
    have g := c _ t.good x.good
    have eq : u.1 = v.1 ∨ u.1 = w.1 ∨ v.1 = w.1 := by grind
    rcases eq with z|z|z
    · exact uv (singular e h p q r s z)
    · exact uw (singular e h p q t x z)
    exact vw (singular e h r s t x z)
  have i := roots_differ e h p q t x uw
  have j := roots_differ e h r s t x vw
  exact uv (identify_root e p r (single_layer e p q r s h) (i.trans j.symm))

#print axioms equation
#print axioms single_layer
#print axioms mixed
end Bounds766.Fano
