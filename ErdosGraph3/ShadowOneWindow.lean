import ErdosGraph3.ShadowOneBase

/-!
# Exact growth away from the marked family

An unmarked edge at x starts a sequence disjoint from
the marked family. If each step adds at most h points,
then every prefix has exactly two points beyond the
linear term, and meets the marked union in at most one.
-/

noncomputable section
namespace Bounds1178.Single
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Trim Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}
  {T R : Finset V → Finset V}

structure Window (H B S : Finset (Finset V)) (h k : ℕ) (x : V) : Prop where
  sub : S ⊆ H
  hit : x ∈ points S
  free : Disjoint B S
  few : #B + #S < k
  size : #(points S) = #S*h+2
  trace : #(points B ∩ points S) ≤ 1

lemma window (a : Sparse H h k) (b : Barrier H h k x B) (s : S ⊆ H)
    (m : x ∈ points S) (d : Disjoint B S)
    (p : #B + #S ≤ k) (u : #(points S) ≤ #S*h+2) : Window H B S h k x := by
  have j := union_subset b.sub s
  have q := card_union_of_disjoint d
  have y : #B < #(B ∪ S) := by
    obtain ⟨e,i,_⟩ := mem_biUnion.mp m
    have t := card_pos.mpr (show S.Nonempty from ⟨e,i⟩)
    omega
  have z : #(B ∪ S)*h+2 ≤ #(insert x (points (B ∪ S))) := by
    by_contra! w
    exact y.not_ge (b.top j ⟨by omega,by omega⟩)
  have f : insert x (points (B ∪ S)) = insert x (points B) ∪ points S := by
    simp only [points,union_biUnion]
    ext v
    simp only [mem_union,mem_insert]
    tauto
  rw [f,q,Nat.add_mul] at z
  have i := b.size
  have h1 := card_union_add_card_inter (insert x (points B)) (points S)
  have h2 : 0 < #(insert x (points B) ∩ points S) :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,m⟩⟩
  have h3 := card_le_card (inter_subset_inter (subset_insert x (points B)) (Subset.refl (points S)))
  refine ⟨s,m,d,?_,by omega,by omega⟩
  by_contra! r
  have v := a.wide j (by omega)
  change k*h+3 < #(points (B ∪ S)) at v
  have h4 := card_le_card (subset_insert x (points (B ∪ S)))
  rw [f] at h4
  rw [show k = #B + #S by omega,Nat.add_mul] at v
  omega

lemma seed (a : Sparse H h k) (b : Barrier H h k x B)
    (p : e ∈ H) (w : x ∈ e) (n : e ∉ B) : Window H B {e} h k x := by
  refine window a b (singleton_subset_iff.mpr p) (by simpa [points] using w)
    (by simp [n]) (by rw [card_singleton]; exact b.few) ?_
  simp [points,a.shape.size p]

#print axioms window
#print axioms seed
end Bounds1178.Single
