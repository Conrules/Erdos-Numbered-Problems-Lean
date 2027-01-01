import ErdosGraph3.TriangleInterfaceDegree

/-!
# Deleting two points of an independent triple

Fix an independent triple I. The remaining two labels
together with any single member of I induce a matching.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {R : V → V → Prop}
  {D A I J B : Finset V} {x y z a b c u v : V}

lemma Matching.le (g : Matching G D) (i : x ∈ D) : #(near G D x) ≤ 1 :=
  card_le_one.mpr fun _ a _ b => g i (mem_near.mp a).1 (mem_near.mp b).1
    (mem_near.mp a).2 (mem_near.mp b).2

lemma Matching.avoid (g : Matching G D) (l : #D = 3) {u v w : V}
    (a : u ∈ D) (b : v ∈ D) (c : w ∈ D) (e : G.Adj v w) (t : u ≠ v) (z : u ≠ w)
    (j : x ∈ D) : ¬ G.Adj u x := by
  have s : ({u,v,w} : Finset V) = D := eq_of_subset_of_card_le (insert_subset a
    (insert_subset b (singleton_subset_iff.mpr c))) (by
      rw [card_insert_of_notMem (by simp [t,z]),card_pair e.ne,l])
  rw [← s] at j
  simp only [mem_insert,mem_singleton] at j
  rcases j with rfl|rfl|rfl
  · exact G.irrefl
  · exact fun y => z (g b a c y.symm e)
  exact fun y => t (g c a b y.symm e.symm)

lemma Paired.remove (h : Paired G D) (i : I ⊆ D) (c : Gᶜ.IsClique (I : Set V)) (l : #I = 3)
    (p : x ∈ I) : Matching G (insert x (D \ I)) := by
  obtain ⟨a,b,e,t⟩ := card_eq_two.mp (show #(I.erase x) = 2 by
    rw [card_erase_of_mem p,l])
  have s : ({a,b} : Finset V) ⊆ I := t ▸ erase_subset _ _
  have u := s (mem_insert_self _ _)
  have v := s (mem_insert_of_mem (mem_singleton_self _))
  have m := h (i u) (i v) (c u v e)
  have z : insert x (D \ I) ⊆ D \ {a,b} := by
    rw [← t]
    exact insert_subset (mem_sdiff.mpr ⟨i p,notMem_erase _ _⟩)
      (sdiff_subset_sdiff Subset.rfl (erase_subset _ _))
  exact fun _ _ _ p q r => m (z p) (z q) (z r)

#print axioms Matching.le
#print axioms Matching.avoid
#print axioms Paired.remove
end Bounds544.Interface
