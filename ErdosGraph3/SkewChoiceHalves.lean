import ErdosGraph3.SkewChoiceShift

/-!
# Choosing the next colour

In at least one colour, at least half the vertices have a
non-neighbourhood containing half the remaining vertices.
-/

noncomputable section
namespace Bounds563.Select
open Finset SimpleGraph Real Bounds563
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

def eligible (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => half #S ≤ #(near Gᶜ x S)

lemma majority (G : SimpleGraph V) (S : Finset V) :
    #S ≤ 2 * #(eligible G S) ∨ #S ≤ 2 * #(eligible Gᶜ S) := by
  have u : S ⊆ eligible G S ∪ eligible Gᶜ S := by
    intro x h
    have l := near_compl G h
    apply mem_union.mpr
    by_cases b : half #S ≤ #(near Gᶜ x S)
    · exact Or.inl (mem_filter.mpr ⟨h,b⟩)
    refine Or.inr (mem_filter.mpr ⟨h,?_⟩)
    rw [compl_compl]
    unfold half at b ⊢
    omega
  have v := (card_le_card u).trans (card_union_le _ _)
  omega

lemma halves (i : x ∈ eligible G S) :
    ∃ P Q : Finset V, P ⊆ S.erase x ∧ Q ⊆ S.erase x ∧ Disjoint P Q ∧
      #P = half #S ∧ #Q = half #S ∧ ∀ y ∈ P, ¬G.Adj x y := by
  obtain ⟨h,c⟩ := mem_filter.mp i
  obtain ⟨P,p,r⟩ := exists_subset_card_eq c
  have f : P ⊆ S.erase x := by
    intro y j
    have e := mem_near.mp (p j)
    exact mem_erase.mpr ⟨e.2.ne.symm,e.1⟩
  have v : half #S ≤ #(S.erase x \ P) := by
    rw [card_sdiff_of_subset f,card_erase_of_mem h,r]
    unfold half
    omega
  obtain ⟨Q,q,s⟩ := exists_subset_card_eq v
  exact ⟨P,Q,f,q.trans sdiff_subset,
    Finset.disjoint_left.mpr fun _ l u => (mem_sdiff.mp (q u)).2 l,
    r,s,fun _ j => (mem_near.mp (p j)).2.2⟩
#print axioms majority
#print axioms halves
end Bounds563.Select
