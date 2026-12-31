import ErdosGraph3.GapLocalCover

/-!
# Comparing the cost of one failure with a smaller domain

A lower bound on the number of extensions in smaller
domains controls each term in the erasure recurrence.
-/

noncomputable section
namespace RamseyGaps.Local
open Finset Real
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z : ℝ}

def Count (F : Finset (Finset V)) (S : Finset V) : ℝ := #(good F S)

lemma count_nn (F : Finset (Finset V)) (S : Finset V) : 0 ≤ Count F S := by
  unfold Count
  positivity

/-- A constraint has b+1 variables. Only activated constraints count. -/
structure System (F : Finset (Finset V)) (b d : ℕ) : Prop where
  size : ∀ B ∈ F, #B = b+1
  degree : ∀ (S : Finset V) (x : V), #(active F S x) ≤ d

def Rate (F : Finset (Finset V)) (z : ℝ) (S : Finset V) :=
  ∀ ⦃T : Finset V⦄, T ⊆ S → z^(#S-#T) * Count F T ≤ Count F S

lemma step_cost (sys : System F b d) (e : x ∈ S)
    (p : Rate F z (S.erase x)) (i : B ∈ active F S x) :
    z^b * (2 * Count F (S \ B)) ≤ 2 * Count F (S.erase x) := by
  obtain ⟨h,l,u⟩ := mem_filter.mp i
  have a : S \ B ⊆ S.erase x :=
    subset_erase.mpr ⟨sdiff_subset,fun j => (mem_sdiff.mp j).2 l⟩
  have c : #(S.erase x)-#(S \ B) = b := by
    rw [card_sdiff_of_subset u,sys.size B h]
    have r := card_le_card u
    rw [sys.size B h] at r
    have := card_erase_add_one e
    omega
  have w := p a
  rw [c] at w
  linarith only [w]
#print axioms step_cost
end RamseyGaps.Local
