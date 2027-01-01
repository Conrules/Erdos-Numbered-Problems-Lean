import ErdosGraph3.RamseyBinsThirtyTwo

/-!
# Pulling the bin colouring back along an embedding

Partition any set of size at most nb by embedding it in the
product of n bins and b slots. In particular this gives the
smallest input case of the six-to-seven stepping-up theorem.
-/

noncomputable section
namespace Bounds562.Step.Bins
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I] {f : V → I}
  {S : Finset V} {i : I} {x : V} {l : List I} {u t : List ℕ} {m r n b : ℕ}

variable {P : List ℕ → Bool} {a : Bool}

variable [Fintype V]

omit [DecidableEq V] [Fintype V] in
lemma capacity (e : V ↪ Fin n × Fin b) (S : Finset V) (i : Fin n) :
    load (fun x => (e x).1) S i ≤ b := by
  let T := S.filter (fun x => (e x).1 = i)
  have h : #T ≤ #(univ : Finset (Fin b)) := by
    apply card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => mem_univ _)
    intro x l y j d
    apply e.injective
    exact Prod.ext ((mem_filter.mp l).2.trans (mem_filter.mp j).2.symm) d
  simpa [load,T] using h

omit [DecidableEq V] in
theorem pullback (h : Valid P n b r) (a : Fintype.card V ≤ n*b) :
    ∃ d : Finset V → Bool, ∀ z, Avoid d r (r+1) z := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin n × Fin b) by simpa using a)
  exact ⟨_,sound h (capacity e)⟩

omit [DecidableEq V] in
theorem small (a : Fintype.card V ≤ 32) :
    ∃ d : Finset V → Bool, ∀ z, Avoid d 7 8 z := pullback checked32 a

#print axioms pullback
#print axioms small
end Bounds562.Step.Bins
