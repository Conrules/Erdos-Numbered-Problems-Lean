import ErdosGraph3.InducedNineNetwork

/-!
# Small path selections must be rectangles

Four active paths require both sides to have size two and the full
rectangle to be present. With five or more paths a length bound suffices.
-/

noncomputable section
namespace Bounds614.Nine
open Finset SimpleGraph Real
open scoped Classical

open Sum (inl inr)
open Assembly (Witness)
open Subdivision
open Junction (SafeAt share)

variable {P : Finset Cell} {A : Finset Branch} {j i : Fin 3}
  {k n m t r : ℕ}

variable {p : 40 ≤ k}

lemma missing {X : Finset (Fin 3)} (e : #X = 2) : ∃ i : Fin 3, X = univ.erase i := by
  have v : ¬ univ ⊆ X := by
    intro h
    have := card_le_card h
    rw [card_univ,Fintype.card_fin,e] at this
    omega
  obtain ⟨i,u,q⟩ := not_subset.mp v
  exact ⟨i,eq_of_subset_of_card_le (fun _ j =>
    mem_erase.mpr ⟨fun b => q (b ▸ j),mem_univ _⟩) (by simp [e])⟩

lemma four (h : Ends (net k p) A P) (e : P.Nonempty) (b : #A ≤ #P) (w : #P ≤ 4) :
    #A = 4 ∧ #P = 4 ∧ ∃ i j, P = rectangle i j := by
  obtain ⟨l,u⟩ := two_parts h e b
  have c := card_toLeft_add_card_toRight (u:=A)
  obtain ⟨i,r⟩ := missing (by omega : #A.toLeft = 2)
  obtain ⟨j,s⟩ := missing (by omega : #A.toRight = 2)
  have a := eq_of_subset_of_card_le (within h) (by
    rw [card_product,show #A.toLeft = 2 by omega,show #A.toRight = 2 by omega]
    omega)
  exact ⟨by omega,by omega,i,j,by rw [a,r,s,rectangle]⟩

theorem sizes (h : Ends (net k p) A P) (e : P.Nonempty) (b : #A ≤ #P)
    (u : t + #P = #A + total (net k p) P) :
    k ≤ t ∧ t ≠ k+2 ∧ (residue k = 2 → mark ∈ P → k < t) := by
  by_cases v : #P ≤ 4
  · obtain ⟨a,l,i,j,r⟩ := four h e b v
    rw [paths,l,a,r] at u
    have f := rectangles (residue k) i j
    have q : (residue k).val = k%4 := rfl
    rw [r]
    obtain ⟨lo,g,more⟩ := f
    refine ⟨by omega,by omega,?_⟩
    intro y z
    have := more y z
    omega
  have m := many_paths (net k p) (by omega : 5 ≤ #P)
    (d:=k/4) (fun x _ => Nat.le_add_right _ _) u
  have := enough_ends h e
  omega

#print axioms missing
#print axioms four
#print axioms sizes
end Bounds614.Nine
