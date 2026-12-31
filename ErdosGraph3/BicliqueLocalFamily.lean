import ErdosGraph3.BicliqueLocalCross

/-!
# The family of forbidden edge sets

Each member has exactly n² edges. A copy in any colour class
supplies a member contained in that class.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

lemma copy_sets (h : completePair n n ⊑ G) :
    ∃ P Q : Finset V, #P = n ∧ #Q = n ∧ joined G P Q := by
  obtain ⟨f⟩ := h
  let a := fun x => f.toHom (Sum.inl x)
  let b := fun y => f.toHom (Sum.inr y)
  have l : Function.Injective a := f.injective.comp Sum.inl_injective
  have r : Function.Injective b := f.injective.comp Sum.inr_injective
  refine ⟨univ.image a,univ.image b,?_,?_,?_⟩
  · rw [card_image_of_injective _ l,card_univ,Fintype.card_fin]
  · rw [card_image_of_injective _ r,card_univ,Fintype.card_fin]
  intro i u j v
  obtain ⟨x,_,rfl⟩ := mem_image.mp u
  obtain ⟨y,_,rfl⟩ := mem_image.mp v
  exact f.toHom.map_rel' (show (completePair n n).Adj (.inl x) (.inr y) by
    simp [completePair,completeBipartiteGraph])

variable [Fintype V]

def allPairs (G : SimpleGraph V) (n : ℕ) :=
  (univ : Finset (Finset V × Finset V)).filter fun p =>
    #p.1 = n ∧ #p.2 = n ∧ joined G p.1 p.2

def family (G : SimpleGraph V) (n : ℕ) :=
  (allPairs G n).image fun p => cross p.1 p.2

lemma mem_family : B ∈ family G n ↔
    ∃ P Q : Finset V, #P = n ∧ #Q = n ∧ joined G P Q ∧ cross P Q = B := by
  simp only [family,allPairs,mem_image,mem_filter,mem_univ,true_and,Prod.exists]
  tauto

lemma size_family (i : B ∈ family G n) : #B = n^2 := by
  obtain ⟨P,Q,p,q,h,rfl⟩ := mem_family.mp i
  rw [h.card,p,q,sq]

lemma sub_family (i : B ∈ family G n) : B ⊆ G.edgeFinset := by
  obtain ⟨P,Q,_,_,h,rfl⟩ := mem_family.mp i
  exact h.sub
#print axioms copy_sets
#print axioms mem_family
#print axioms size_family
#print axioms sub_family
end Bounds560.Local
