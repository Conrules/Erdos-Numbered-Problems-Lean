import ErdosGraph3.ConfigLinkSpace

/-!
# Projection with a reduced forbidden edge count

Put the entire block back when lifting a dense configuration.
The projected system on the remaining edges therefore already
avoids s minus the block size edges on v vertices. We can add
back the number of edges in the block anywhere.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


variable {T : Finset V → Finset V}

lemma Projection.uniform (t : Projection E u T) : Uniform (E.image T) u := by
  intro e i
  obtain ⟨f,h,rfl⟩ := mem_image.mp i
  exact t.size h

lemma Projection.cover (t : Projection E u T) (w : Uniform E (d+u)) (q : F ⊆ E) :
    #(ground F) ≤ #(ground (F.image T)) + d * #F := by
  rw [mul_comm]
  let D := ground (F.image T)
  have p : ∀ e ∈ F, #(D ∪ e) ≤ #D+d := by
    intro e i
    have y : T e ⊆ D ∩ e := subset_inter (member (mem_image_of_mem T i)) (t.sub (q i))
    have a := card_le_card y
    have z := card_union_add_card_inter D e
    rw [t.size (q i)] at a
    rw [w (q i)] at z
    omega
  exact (card_le_card subset_union_right).trans (Bounds1178.Many.extend_many p)

theorem project_with_block (b : Block H B d s) (a : Avoid H (d*s+v) s)
    (w : Uniform H (d+u)) (t : Projection (H \ B) u T) :
    Avoid ((H \ B).image T) v (s - #B) := by
  intro E i z
  obtain ⟨F,j,rfl⟩ := subset_image_iff.mp i
  have h : #F = s - #B :=
    (card_image_of_injOn (t.inj.mono (show (F : Set (Finset V)) ⊆ ↑(H \ B) from j))).symm.trans z
  have p := b.small
  have y := b.free a j (by omega)
  have x := t.cover (w.sub sdiff_subset) j
  omega

theorem pad (a : Avoid E v (s-m)) (q : m ≤ s) (p : E ⊆ F) (z : #F ≤ #E + m) :
    Avoid F v s := by
  intro S i h
  have b := card_le_card (union_subset p i)
  have y := card_union_add_card_inter E S
  obtain ⟨G,w,h'⟩ := exists_subset_card_eq (show s-m ≤ #(E ∩ S) by omega)
  exact (a (w.trans inter_subset_left) h').trans_le
    (card_le_card (ground_sub (w.trans inter_subset_right)))

#print axioms Projection.cover
#print axioms project_with_block
#print axioms pad
end Bounds1157.Links
