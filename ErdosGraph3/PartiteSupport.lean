import ErdosGraph3.PartiteMaximum

/-!
# Removing the r vertices of a common part

Relabel on the complementary set. This improves the finite
recurrence by evaluating the preceding extremal number at
n−r rather than n.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


lemma copy_map {W : Type} (j : V ↪ W) (b : ContainsBox H t r) :
    ContainsBox (rename j H) t r := by
  obtain ⟨f,p⟩ := b
  refine ⟨f.trans j,fun z => mem_image.mpr ⟨_,p z,?_⟩⟩
  simp only [transversal,map_eq_image,image_image,Function.comp_def,Function.Embedding.trans_apply]

theorem restrict {D : Finset V} (w : Uniform H t) (h : ¬ContainsBox H t r)
    (l : ground H ⊆ D) (z : #D = n) : #H ≤ boxNumber n t r := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card D = n by simpa using z)
  let j : Fin n ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ D))
  let g (f : Finset V) := (f.subtype (· ∈ D)).map e.toEmbedding
  let K := H.image g
  have a (f) (i : f ∈ H) : (g f).map j = f := by
    unfold g
    rw [Finset.map_map]
    have p : e.toEmbedding.trans j = Function.Embedding.subtype (· ∈ D) := by
      ext x
      exact congrArg Subtype.val (e.symm_apply_apply x)
    rw [p]
    exact subtype_map_of_mem (fun _ q => l (member i q))
  have b : rename j K = H := by
    unfold rename K
    rw [image_image]
    exact (image_congr (g := id) a).trans image_id
  have m : Uniform K t := by
    intro f i
    have u : f.map j ∈ H := by
      rw [← b]
      exact mem_image_of_mem _ i
    exact (card_map ..).symm.trans (w u)
  have k : ¬ContainsBox K t r := by
    intro p
    exact h (by rw [← b]; exact copy_map j p)
  rw [← b,rename_card]
  exact le_box m k

theorem smaller [Fintype V] {D : Finset V} (h : ¬ContainsBox H (t+1) r) (i : #D = r) :
    #(common H t D) ≤ boxNumber (Fintype.card V - r) t r := by
  apply restrict common_size (fun m => h (extend_box i m)) (D := Dᶜ)
  · intro x l
    obtain ⟨e,j,k⟩ := mem_biUnion.mp l
    exact mem_compl.mpr (fun p => (in_common j p).1 k)
  · rw [card_compl,i]

#print axioms copy_map
#print axioms restrict
#print axioms smaller
end Bounds1158
