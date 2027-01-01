import ErdosGraph3.TriangleUniversalTests

/-!
# Local restrictions forced by the tests

For each label that is not safe, choose one outside
contact witnessing failure. For all other labels choose
the empty contact.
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

lemma Tests.pair (i : Legal G X A) (j : Legal G X B) (d : Disjoint A B) :
    Compatible H Y ⊤ univ (F ∘ twoContacts A B) := by
  apply compatible (h.edge i j d)
  intro a _
  cases a
  · exact h.sub j
  exact h.sub i

lemma Tests.separate (i : Legal G X A) (j : Legal G X B) (d : Disjoint A B) :
    Disjoint (F A) (F B) :=
  (h.pair i j d).apart true (mem_univ _) false (mem_univ _) (by simp)

lemma Tests.independent (i : Legal G X A) : Hᶜ.IsClique (↑(F A) : Set W) :=
  (h.pair i (show Legal G X ∅ from ⟨empty_subset _,by simp,by simp⟩)
    (by simp)).stable true (mem_univ _)

lemma Tests.zero : F ∅ = ∅ := by
  have p : Legal G X ∅ := ⟨empty_subset _,by simp,by simp⟩
  exact disjoint_self.mp (h.separate p p (by simp))

lemma Tests.fresh : Limited H Y 2 := by
  have p : Legal G X ∅ := ⟨empty_subset _,by simp,by simp⟩
  exact (h.pair p p (by simp)).inside

theorem Tests.contacts (P : Finset W) :
    ∃ N : V → Finset V, (∀ x ∈ X, Legal G X (N x)) ∧ (∀ x ∈ X, Disjoint P (F (N x))) ∧
      ∀ x ∈ X, x ∉ N x → Secured G X F P x := by
  have choice (x) : ∃ A, Legal G X A ∧ Disjoint P (F A) ∧ (x ∉ A → Secured G X F P x) := by
    by_cases b : Secured G X F P x
    · exact ⟨∅,⟨empty_subset _,by simp,by simp⟩,by rw [h.zero];simp,fun _ => b⟩
    unfold Secured at b
    push Not at b
    obtain ⟨A,i,j,k⟩ := b
    exact ⟨A,i,disjoint_right.mpr k,fun q => (q j).elim⟩
  choose N a c w using choice
  exact ⟨N,fun x _ => a x,fun x _ => c x,fun x _ => w x⟩

#print axioms Tests.separate
#print axioms Tests.independent
#print axioms Tests.zero
#print axioms Tests.fresh
#print axioms Tests.contacts
end Bounds544.Interface
