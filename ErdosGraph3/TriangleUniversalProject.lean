import ErdosGraph3.TriangleUniversalContacts

/-!
# Independent exterior tests force the projection

Use one isolated exterior vertex per label with the chosen
contacts. The labels occurring on both sides of any old
independent set are safe. Counting the union and intersection
of its two parts gives exactly the required loss of one.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {C : SimpleGraph U}
  {X A B I : Finset V} {Y P : Finset W} {S T : Finset U} {J : Finset (V ⊕ U)}
  {x y : V} {v w : W} {a b : U} {F : Finset V → Finset W} {N : U → Finset V}
  {k : ℕ}

variable (h : Tests G X H Y F)
include h

theorem Tests.project (i : P ⊆ Y) (q : Hᶜ.IsClique (P : Set W)) :
    ∃ I ⊆ X, Gᶜ.IsClique (I : Set V) ∧ #P ≤ #I+1 ∧
      ∀ x ∈ I, Secured G X F P x := by
  by_contra e
  have s : 1 < #P := by
    by_contra! v
    exact e ⟨∅,empty_subset _,by simp,by simpa using v,by simp⟩
  obtain ⟨N,l,d,u⟩ := h.contacts P
  have t : Limited (glue G ⊥ N)ᶜ (X.disjSum X) (#X + (#P-2)) := by
    intro J a b
    obtain ⟨g,_,j⟩ := halves b
    let I := J.toLeft ∩ J.toRight
    have c : I ⊆ X := inter_subset_left.trans (left a)
    have w : #I ≤ #P-2 := by
      by_contra! y
      refine e ⟨I,c,g.subset (coe_subset.mpr inter_subset_left),by omega,?_⟩
      intro x k
      obtain ⟨v,r⟩ := mem_inter.mp k
      exact u _ (c k) (disjoint_left.mp (j _ r) v)
    have n := card_le_card (union_subset (left a) (right a))
    have m := card_union_add_card_inter J.toLeft J.toRight
    have o := J.card_toLeft_add_card_toRight
    unfold I at w
    omega
  have r : (⊥ : SimpleGraph V)ᶜ.IsClique (X : Set V) :=
    fun _ _ _ _ v => ⟨v,fun b => b.elim⟩
  have z := h.empty N l _ t (disjSum_mono i Subset.rfl) (combine (N := F ∘ N) q r d)
  rw [card_disjSum] at z
  omega

#print axioms Tests.project
end Bounds544.Interface
