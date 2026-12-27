import ErdosGraph3.OctetArray

/-!
# Selecting a set without a forbidden pattern

Consider elements in decreasing order of weight. Keep an element
unless this would complete a forbidden pattern. Each rejected
element has a witness using only itself and elements retained at
the same or higher weight. The witnesses are distinct even if
many weights coincide.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def Free (bad : Finset α → Prop) (A : Finset α) := ∀ E ⊆ A, ¬bad E

def Witness (w : α → ℕ) (bad : Finset α → Prop) (A : Finset α) (e : α) :=
  ∃ E, bad E ∧ e ∈ E ∧ E ⊆ insert e A ∧ ∀ f ∈ E, w e ≤ w f

theorem select_aux (w : α → ℕ) (bad : Finset α → Prop) (Q A : Finset α)
    (ha : Free bad A) (ord : ∀ e ∈ Q, ∀ f ∈ A, w e ≤ w f) :
    ∃ B, A ⊆ B ∧ B ⊆ A ∪ Q ∧ Free bad B ∧ ∀ e ∈ Q, e ∉ B → Witness w bad B e := by
  induction Q using Finset.strongInductionOn generalizing A with
  | _ Q ih =>
    by_cases hq : Q.Nonempty
    · obtain ⟨e,he,mx⟩ := exists_max_image Q w hq
      have sm := erase_ssubset he
      by_cases good : Free bad (insert e A)
      · have o (x) (hx : x ∈ Q.erase e) (f) (hf : f ∈ insert e A) : w x ≤ w f := by
          rcases mem_insert.mp hf with rfl|hf
          · exact mx _ (mem_of_mem_erase hx)
          exact ord _ (mem_of_mem_erase hx) _ hf
        obtain ⟨B,hs,ht,hf,hw⟩ := ih _ sm _ good o
        refine ⟨B,(subset_insert _ _).trans hs,ht.trans ?_,hf,?_⟩
        · exact union_subset (insert_subset (mem_union_right _ he) subset_union_left)
            ((erase_subset _ _).trans subset_union_right)
        intro x hx hb
        have ne : x ≠ e := fun eq => hb (hs (eq.symm ▸ mem_insert_self _ _))
        exact hw _ (mem_erase.mpr ⟨ne,hx⟩) hb
      obtain ⟨B,hs,ht,hf,hw⟩ := ih _ sm _ ha (fun x hx => ord x (mem_of_mem_erase hx))
      refine ⟨B,hs,ht.trans (union_subset_union (Subset.refl _) (erase_subset _ _)),hf,?_⟩
      intro x hx hb
      by_cases ne : x = e
      · subst x
        unfold Free at good
        push Not at good
        obtain ⟨E,hs',hE⟩ := good
        have mem : e ∈ E := by
          by_contra nom
          exact ha E (fun i hi => (mem_insert.mp (hs' hi)).resolve_left
            (fun eq => nom (eq ▸ hi))) hE
        refine ⟨E,hE,mem,hs'.trans (insert_subset_insert _ hs),?_⟩
        intro i hi
        rcases mem_insert.mp (hs' hi) with rfl|hi
        · exact le_rfl
        exact ord _ he _ hi
      exact hw _ (mem_erase.mpr ⟨ne,hx⟩) hb
    refine ⟨A,Subset.refl _,subset_union_left,ha,?_⟩
    exact fun e he => (hq ⟨e,he⟩).elim

theorem select (w : α → ℕ) (bad : Finset α → Prop) (P : Finset α) (h : ¬bad ∅) :
    ∃ A ⊆ P, Free bad A ∧ ∀ e ∈ P \ A, Witness w bad A e := by
  obtain ⟨A,_,hu,hf,hw⟩ := select_aux w bad P ∅
    (fun E hs => by rw [subset_empty.mp hs]; exact h) (by simp)
  rw [empty_union] at hu
  exact ⟨A,hu,hf,fun e he => hw _ (mem_sdiff.mp he).1 (mem_sdiff.mp he).2⟩

#print axioms select
end Bounds811.Octet
