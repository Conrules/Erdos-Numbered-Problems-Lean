import ErdosGraph3.GapBiasedRecurrence

/-!
# Bounding one family of failures

Compare with the value on the domain before extension.
Each colour will be charged at most one quarter of this
value, with a different constraint size and degree.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

def Growth (F H : Finset (Finset V)) (w z : ℝ) (S : Finset V) :=
  ∀ ⦃T : Finset V⦄, T ⊆ S → z^(#S-#T) * value F H w T ≤ value F H w S

lemma loss (sys : System C b d) (e : x ∈ S) (a₀ : 0 ≤ a)
    (p : Growth F H w z (S.erase x)) (i : B ∈ active C S x) :
    z^b * (a^#B * value F H w (S \ B)) ≤ a^(b+1) * value F H w (S.erase x) := by
  obtain ⟨h,l,u⟩ := active_mem i
  have c : #(S.erase x)-#(S \ B) = b := by
    rw [card_sdiff_of_subset u,sys.size B h]
    have r := card_le_card u
    rw [sys.size B h] at r
    have := card_erase_add_one e
    omega
  have v := p (domain l)
  rw [c] at v
  rw [sys.size B h,mul_left_comm]
  exact mul_le_mul_of_nonneg_left v (pow_nonneg a₀ _)

theorem charge (sys : System C b d) (e : x ∈ S) (a₀ : 0 ≤ a) (w₀ : 0 ≤ w)
    (z₀ : 0 < z) (p : Growth F H w z (S.erase x))
    (u : 4*(d:ℝ)*a^(b+1) ≤ z^b) :
    4 * (∑ B ∈ active C S x, a^#B * value F H w (S \ B)) ≤ value F H w (S.erase x) := by
  have r : z^b * (∑ B ∈ active C S x, a^#B * value F H w (S \ B)) ≤
      (d:ℝ) * (a^(b+1) * value F H w (S.erase x)) := by
    rw [mul_sum]
    refine (sum_le_sum fun B i => loss sys e a₀ p i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sys.degree _ _))
      (mul_nonneg (pow_nonneg a₀ _) (mass_nn w₀ _ _))
  apply le_of_mul_le_mul_left _ (pow_pos z₀ b)
  have v : 0 ≤ value F H w (S.erase x) := mass_nn w₀ _ _
  linarith only [r,mul_le_mul_of_nonneg_right u v]
#print axioms loss
#print axioms charge
end RamseyGaps.Biased
