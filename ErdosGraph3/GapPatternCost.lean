import ErdosGraph3.GapPatternCover

/-!
# Bounding the loss from a violated constraint

Use growth on the smaller domain before the variable x was added.
-/

noncomputable section
namespace RamseyGaps.Pattern
open Finset Real
open RamseyGaps.Local (System active)
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z M : ℝ}
  {C : Finset V → Finset (Finset V)}

def Count (C : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (S : Finset V) : ℝ :=
  #(good C F S)

lemma count_nn (C : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (S : Finset V) :
    0 ≤ Count C F S := by
  unfold Count
  positivity

def Rate (C : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (z : ℝ) (S : Finset V) :=
  ∀ ⦃T : Finset V⦄, T ⊆ S → z^(#S-#T) * Count C F T ≤ Count C F S

lemma step_cost (sys : System F b d) (bound : ∀ B ∈ F, (#(C B):ℝ) ≤ M)
    (e : x ∈ S) (p : Rate C F z (S.erase x)) (i : B ∈ active F S x) :
    z^b * (#(C B) * Count C F (S \ B)) ≤ M * Count C F (S.erase x) := by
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
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ) ≤ #(C B))).trans
    (mul_le_mul_of_nonneg_right (bound B h) (count_nn _ _ _))
#print axioms step_cost
end RamseyGaps.Pattern
