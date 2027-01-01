import ErdosGraph3.TreeBushSubsets

/-!
# Deleting one vertex per marked edge

Every sample contains a subset missing all the marked edges,
at the cost of at most one vertex per marked edge lying entirely
inside the sample.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

def Marks (S : Finset V) (F : Finset (Finset V)) (t : ℕ) :=
  ∀ T ⊆ S, (∀ E ∈ F, ¬ E ⊆ T) → #T ≤ t

def inside (F : Finset (Finset V)) (T : Finset V) := F.filter (fun E => E ⊆ T)

lemma prune (v : ∀ E ∈ F, E.Nonempty) (T : Finset V) :
    ∃ U ⊆ T, (∀ E ∈ F, ¬ E ⊆ U) ∧ #T ≤ #U + #F := by
  induction F using Finset.induction_on with
  | empty => exact ⟨T,Subset.rfl,by simp,by simp⟩
  | @insert E F e ih =>
    obtain ⟨U,u,g,q⟩ := ih (fun X i => v X (mem_insert_of_mem i))
    obtain ⟨x,a⟩ := v E (mem_insert_self _ _)
    refine ⟨U.erase x,(erase_subset _ _).trans u,?_,?_⟩
    · intro X i j
      rcases mem_insert.mp i with rfl|i
      · exact notMem_erase x U (j a)
      exact g _ i (j.trans (erase_subset _ _))
    rw [card_insert_of_notMem e]
    have l := card_le_card (show U ⊆ insert x (U.erase x) by
      intro y t
      by_cases w : y = x
      · exact mem_insert.mpr (.inl w)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨w,t⟩)))
    have := card_insert_le x (U.erase x)
    omega

theorem charged (w : Marks S F t) (v : ∀ E ∈ F, E.Nonempty)
    (i : T ⊆ S) : #T ≤ t + #(inside F T) := by
  obtain ⟨U,u,g,q⟩ := prune (F := inside F T) (fun _ h => v _ (mem_filter.mp h).1) T
  have l : #U ≤ t := w U (u.trans i) fun E h a =>
    g E (mem_filter.mpr ⟨h,a.trans u⟩) a
  omega

#print axioms prune
#print axioms charged
end Bounds564.Edits
