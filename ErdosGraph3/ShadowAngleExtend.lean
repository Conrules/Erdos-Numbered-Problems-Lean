import ErdosGraph3.ShadowAngleStart

/-!
# Why a second contact with the core is impossible

A new edge determined by two points already in the growing
family cannot belong to the core. It must add exactly h
vertices even relative to the entire core and so makes
no new contact with that core.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

lemma Fit.add (w : Fit H B S h k e) (c : Core H h k e B) (a : Sparse H h k)
    (l : Linear H h) (p : g ∈ H) (n : g ∉ S)
    (m : x ∈ points S) (t : y ∈ points S) (u : x ∈ g) (v : y ∈ g) (d : x ≠ y) :
    Fit H B (insert g S) h k e ∧ points S ∩ g = {x,y} := by
  have r : g ∉ B := by
    intro i
    have b := w.trace m (Trim.in_union i u)
    have j := w.trace t (Trim.in_union i v)
    exact n ((l.unique a.shape (c.sub c.hit) p b j u v d) ▸ w.hit)
  have i : g ∉ B ∪ S := fun q => (mem_union.mp q).elim r n
  have b := card_insert_of_notMem i
  have f := w.few
  have z := w.size
  have m' : x ∈ points (B ∪ S) := more subset_union_right m
  have t' : y ∈ points (B ∪ S) := more subset_union_right t
  have y1 := grows a.shape p u v m' t' d
  rw [← extend] at y1
  have g1 := card_le_card (show B ⊆ B ∪ S from subset_union_left)
  have q := c.limit a (insert_subset p (union_subset c.sub w.sub))
    (mem_insert_of_mem (mem_union_left _ c.hit)) (by omega) (by omega)
    (by rw [b,Nat.add_mul,one_mul]; omega)
  have q1 := q.2
  rw [b,Nat.add_mul,one_mul] at q1
  have j := card_union_add_card_inter (points (B ∪ S)) g
  rw [← extend,a.shape.size p] at j
  have j1 : #(points (B ∪ S) ∩ g) ≤ 2 := by omega
  have j2 : #(points S ∩ g) ≤ 2 :=
    (card_le_card (inter_subset_inter (more subset_union_right) (Subset.refl g))).trans j1
  have h0 : B ∪ insert g S = insert g (B ∪ S) := by ext; simp
  refine ⟨⟨insert_subset p w.sub,mem_insert_of_mem w.hit,by rw [h0]; exact q.1,
    by rw [h0]; exact q.2,?_,w.loose.add a.shape l w.sub p j2⟩,two_meet m t u v d j2⟩
  intro o s a1
  rw [extend] at s
  apply w.trace _ a1
  rcases mem_union.mp s with z1|z1
  · exact z1
  have j3 : o ∈ points (B ∪ S) ∩ g := mem_inter.mpr ⟨more subset_union_left a1,z1⟩
  rw [two_meet m' t' u v d j1,mem_insert,mem_singleton] at j3
  rcases j3 with rfl|rfl
  · exact m
  · exact t

#print axioms Fit.add
end Bounds1178.Angles
