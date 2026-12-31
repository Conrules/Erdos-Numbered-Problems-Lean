import ErdosGraph3.ConfigLinkBase

/-!
# Relabeling arbitrary supports

The ambient set of a link can be reduced to the complement
of the vertices removed. This works even for empty supports.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


variable {W : Type}

def rename (j : V ↪ W) (H : Finset (Finset V)) := H.image (Finset.map j)

lemma rename_card (j : V ↪ W) (H : Finset (Finset V)) : #(rename j H) = #H :=
  card_image_of_injective H (map_injective j)

lemma rename_ground (j : V ↪ W) (F : Finset (Finset V)) :
    ground (rename j F) = (ground F).map j := by
  ext z
  constructor
  · intro m
    obtain ⟨f,i,p⟩ := mem_biUnion.mp m
    obtain ⟨e,h,rfl⟩ := mem_image.mp i
    obtain ⟨x,d,rfl⟩ := mem_map.mp p
    exact mem_map.mpr ⟨x,member h d,rfl⟩
  · intro m
    obtain ⟨x,d,rfl⟩ := mem_map.mp m
    obtain ⟨e,h,b⟩ := mem_biUnion.mp d
    exact member (mem_image_of_mem _ h) (mem_map.mpr ⟨x,b,rfl⟩)

lemma rename_iff (j : V ↪ W) :
    Uniform (rename j H) r ∧ Avoid (rename j H) v s ↔ Uniform H r ∧ Avoid H v s := by
  constructor
  · rintro ⟨p,q⟩
    constructor
    · intro e i
      exact (card_map (f := j) (s := e)).symm.trans (p (mem_image_of_mem _ i))
    · intro F i z
      have w := q (F := rename j F) (image_mono _ i) ((rename_card j F).trans z)
      rwa [rename_ground,card_map] at w
  · rintro ⟨p,q⟩
    constructor
    · intro f i
      obtain ⟨e,h,rfl⟩ := mem_image.mp i
      rw [card_map,p h]
    · intro G i z
      obtain ⟨F,h,rfl⟩ := subset_image_iff.mp i
      change v < #(ground (rename j F))
      rw [rename_ground,card_map]
      exact q h ((rename_card j F).symm.trans z)

theorem on_support (p : Uniform H r) (q : Avoid H v s) {D : Finset V}
    (i : ground H ⊆ D) (z : #D = n) : #H ≤ ex n r v s := by
  let K := H.image (fun e => e.subtype (· ∈ D))
  let j : D ↪ V := Function.Embedding.subtype _
  have b : rename j K = H := by
    unfold rename K
    rw [image_image]
    exact image_congr (g := id) (fun _ m => subtype_map_of_mem (fun _ l => i (member m l)))
      |>.trans image_id
  have w := (rename_iff (H := K) (r := r) (v := v) (s := s) j).mp (by rw [b]; exact ⟨p,q⟩)
  let k := (Fintype.equivFinOfCardEq (show Fintype.card D = n by simpa using z)).toEmbedding
  obtain ⟨a,c⟩ := (rename_iff k).mpr w
  have m := le_ex a c
  rw [rename_card] at m
  rwa [← b,rename_card]

#print axioms rename_iff
#print axioms on_support
end Bounds1157.Links
