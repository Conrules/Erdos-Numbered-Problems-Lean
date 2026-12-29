import ErdosGraph3.ForcingFixed

/-!
# Attainment and comparisons for the fixed-pattern threshold

For a feasible edge count the infimum is a natural number
and has a witness. We keep the actual minimizer available
so that a structural constraint on it can be used in the
edge-deletion argument.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

variable {s t d : ℕ} {A : Finset (Fin k)} {B : Finset (Fin n)}

open scoped ENat

theorem minimum (n : ℕ) (h : l ≤ k.choose 2) :
    ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = l ∧
      (extremalNumber n H : ℕ∞) = minExtremalNumber n k l := by
  let S : Set ℕ := {e | ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = l ∧ extremalNumber n H = e}
  obtain ⟨F,_,eq⟩ := choose_edges (h.trans_eq (full k).symm)
  have p : S.Nonempty := ⟨_,F,eq,rfl⟩
  obtain ⟨H,w,r⟩ : ∃ H : SimpleGraph (Fin k),
      H.edgeSet.ncard = l ∧ extremalNumber n H = sInf S := Nat.sInf_mem p
  refine ⟨H,w,le_antisymm (all_patterns fun J e => ?_) (by_pattern _ w)⟩
  rw [r]
  exact Nat.sInf_le (s := S) ⟨J,e,rfl⟩

theorem variable_le_fixed (n k l : ℕ) :
    ((forcingNumber n k l - 1 : ℕ) : ℕ∞) ≤ minExtremalNumber n k l := by
  apply all_patterns
  intro H e
  apply Nat.sub_le_iff_le_add.mpr
  refine forcing_le fun G v => ⟨H,e,?_⟩
  by_contra c
  have := free_le (show H.Free G from c)
  omega

lemma fixed_bound (n : ℕ) (h : l ≤ H.edgeSet.ncard) :
    minExtremalNumber n k l ≤ extremalNumber n H :=
  (fixed_monotone n k h).trans (by_pattern _ rfl)

lemma no_loss (sub : K ≤ H) (c : H.edgeSet.ncard ≤ K.edgeSet.ncard) : K = H := by
  rw [edges,edges] at c
  exact edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono sub) c)


lemma Survives.drop (h : Survives K H a) (w : b ≤ K.edgeSet.ncard) :
    ∃ J : SimpleGraph (Fin k), J.edgeSet.ncard = b ∧ Survives J H a := by
  obtain ⟨J,s,e⟩ := choose_edges w
  exact ⟨J,e,fun _ t p => IsContained.mono_left s (h _ t p)⟩

#print axioms minimum
#print axioms variable_le_fixed
#print axioms fixed_bound
end Bounds766
