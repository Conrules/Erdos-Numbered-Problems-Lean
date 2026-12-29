import ErdosGraph3.ForcingCut
import ErdosGraph3.ForcingStrict
import Mathlib.Tactic.Ring

/-!
# The two extremal uses of a balanced cut

A host cut excludes every nonbipartite graph. Conversely,
a pattern with exactly ⌊k²/4⌋ edges that fits in a cut is
itself a complete cut. Both facts are finite.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

variable {s t d : ℕ} {A : Finset (Fin k)} {B : Finset (Fin n)}

lemma product_bound (s t : ℕ) : s*t ≤ (s+t)^2/4 := by
  have : 4*(s*t) ≤ (s+t)^2 := by
    rcases le_total s t with h|h
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  omega

lemma half_product (k : ℕ) : k/2 * (k-k/2) = k^2/4 := by
  let a := k/2
  change a*(k-a) = k^2/4
  rcases (show k = 2*a ∨ k = 2*a+1 by dsimp [a]; omega) with e|e
  · have v : k-a = a := by omega
    have u : k^2 = 4*(a*a) := by rw [e]; ring
    rw [v,u]
    omega
  have v : k-a = a+1 := by omega
  have u : k^2 = 4*(a*(a+1))+1 := by rw [e]; ring
  rw [v,u]
  omega

theorem balanced (k : ℕ) :
    ∃ A : Finset (Fin k), #A = k/2 ∧ #(Aᶜ) = k-k/2 ∧
      (across A).edgeSet.ncard = k^2/4 := by
  obtain ⟨A,_,u⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k)))
    (n := k/2) (by simp; omega)
  have v := across_total A
  have w : #(Aᶜ) = k-k/2 := by omega
  exact ⟨A,u,w,by rw [across_size,u,w,half_product]⟩

lemma across_cap (A : Finset (Fin k)) : (across A).edgeSet.ncard ≤ k^2/4 := by
  have u := product_bound #A #(Aᶜ)
  rw [across_size]
  rwa [across_total] at u

theorem contained_in_cut (h : extremalNumber n H < n^2/4) :
    ∃ A, H ≤ across A := by
  obtain ⟨B,_,_,e⟩ := balanced n
  apply pullback (B := B)
  by_contra c
  have := free_le (show H.Free (across B) from c)
  omega

theorem full_pattern (w : H.edgeSet.ncard = k^2/4)
    (h : extremalNumber n H < n^2/4) : ∃ A, H = across A := by
  obtain ⟨A,t⟩ := contained_in_cut h
  exact ⟨A,no_loss t ((across_cap A).trans_eq w.symm)⟩

#print axioms balanced
#print axioms contained_in_cut
#print axioms full_pattern
end Bounds766
