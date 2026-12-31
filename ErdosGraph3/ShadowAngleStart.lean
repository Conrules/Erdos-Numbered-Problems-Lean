import ErdosGraph3.ShadowAngleLoose

/-!
# An angle leaving the core

A second edge outside the core that meets its root
has exactly one vertex in the union of the core.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

structure Fit (H B S : Finset (Finset V)) (h k : ℕ) (e : Finset V) : Prop where
  sub : S ⊆ H
  hit : e ∈ S
  few : #(B ∪ S) < k
  size : #(points (B ∪ S)) = #(B ∪ S)*h+3
  trace : ∀ ⦃x⦄, x ∈ points S → x ∈ points B → x ∈ e
  loose : Loose S h

lemma Fit.small (t : Fit H B S h k e) : #S < k :=
  lt_of_le_of_lt (card_le_card subset_union_right) t.few

lemma start (c : Core H h k e B) (a : Sparse H h k) (l : Linear H h)
    (s : Fork H x e f) (n : f ∉ B) : Fit H B {e,f} h k e := by
  have d : #(insert f B) = #B+1 := card_insert_of_notMem n
  have p : x ∈ points B := Trim.in_union c.hit s.fst
  have b := Trim.union_incident p s.snd
  rw [a.shape.size s.right,← extend] at b
  have y := c.size
  have r := c.few
  have q := c.limit a (insert_subset s.right c.sub) (mem_insert_of_mem c.hit)
    (by omega) (by omega) (by rw [d,Nat.add_mul,one_mul]; omega)
  rw [d,Nat.add_mul,one_mul] at q
  have j : B ∪ {e,f} = insert f B := by
    ext t
    simp only [mem_union,mem_insert,mem_singleton]
    have : t = e → t ∈ B := fun w => w.symm ▸ c.hit
    tauto
  have i : ({e,f} : Finset (Finset V)) ⊆ H :=
    insert_subset s.left (singleton_subset_iff.mpr s.right)
  refine ⟨i,mem_insert_self _ _,by rw [j,d]; exact q.1,?_,?_,loose_small l i (card_pair s.ne).le⟩
  · rw [j,d,Nat.add_mul,one_mul]
    exact q.2
  · intro z m t
    have v := card_union_add_card_inter (points B) f
    rw [a.shape.size s.right,← extend] at v
    have w : points B ∩ f = {x} := by
      symm
      refine eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨p,s.snd⟩)) ?_
      rw [card_singleton]
      omega
    simp [points] at m
    rcases m with m|m
    · exact m
    have u : z ∈ points B ∩ f := mem_inter.mpr ⟨t,m⟩
    rw [w,mem_singleton] at u
    exact u.symm ▸ s.fst

#print axioms Fit.small
#print axioms start
end Bounds1178.Angles
