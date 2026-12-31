import ErdosGraph3.ShadowUniformBase

/-!
# Erdős 1178 for any prescribed number of edges

Use h = r−2. No k edges may be supported on kh+3
vertices. A collection of edges each adding at most
h vertices to a fixed set has a simple union bound.
-/

noncomputable section
namespace Bounds1178.Many
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

structure Sparse (H : Finset (Finset V)) (h k : ℕ) : Prop where
  shape : Shape H h
  wide : ∀ ⦃F : Finset (Finset V)⦄, F ⊆ H → #F = k → k*h+3 < #(F.biUnion id)

lemma Sparse.mono (a : Sparse H h k) (t : E ⊆ H) : Sparse E h k :=
  ⟨a.shape.mono t,fun _ s => a.wide (s.trans t)⟩

lemma extend_many (t : ∀ g ∈ F, #(D ∪ g) ≤ #D+h) :
    #(D ∪ F.biUnion id) ≤ #D + #F*h := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert g F m ih =>
    have b := ih (fun j u => t j (mem_insert_of_mem u))
    have c := t g (mem_insert_self _ _)
    have d := card_union_add_card_inter (D ∪ F.biUnion id) (D ∪ g)
    have u := card_le_card (show D ⊆ (D ∪ F.biUnion id) ∩ (D ∪ g) from
      subset_inter subset_union_left subset_union_left)
    have w : D ∪ (insert g F).biUnion id = (D ∪ F.biUnion id) ∪ (D ∪ g) := by
      rw [biUnion_insert,id_eq]
      ext x
      simp only [mem_union]
      tauto
    rw [w,card_insert_of_notMem m,Nat.add_mul,one_mul]
    omega

lemma Sparse.too_many (a : Sparse H h k) (t : F ⊆ H)
    (p : k ≤ #F) (q : #(F.biUnion id) ≤ k*h+3) : False := by
  obtain ⟨E,b,c⟩ := exists_subset_card_eq p
  have u : E.biUnion id ⊆ F.biUnion id := by
    intro x m
    obtain ⟨e,r,s⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨e,b r,s⟩
  exact (not_lt.mpr ((card_le_card u).trans q)) (a.wide (b.trans t) c)

#print axioms Sparse.mono
#print axioms extend_many
#print axioms Sparse.too_many
end Bounds1178.Many
