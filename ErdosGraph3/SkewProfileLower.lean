import ErdosGraph3.SkewProfileSaving

/-!
# A strict gain at every interior density

For 0 < α < 1/2 the lower coefficient for F(n,α) is strictly
larger than 1/(2(log 2 − H(α))). Logarithms are natural.
-/

noncomputable section
namespace Bounds563.Profile
open Finset SimpleGraph Filter Real Bounds563 Bounds563.Select Bounds563.Plan Bounds563.Entropy
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℝ}

lemma better (a : 0 < α) (b : α < 1/2) :
    0 < exponent α ∧ exponent α < 2*rate α := by
  obtain ⟨v,_,r⟩ := range_tilt a b
  constructor
  · exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (rate_nn _) (rate_pos r)) (saving a b)
  have h : 0 < 1-α := by linarith
  have q : 0 < 1-2*α := by linarith
  exact sub_lt_self _ (show 0 < gain α by unfold gain;positivity)

theorem lower (a : 0 < α) (b : α < 1/2)
    (p : 0 < c) (f : c*exponent α < 1) :
    ∀ᶠ n : ℕ in atTop, c * log n < (F n α:ℝ) := by
  obtain ⟨v,l,r⟩ := range_tilt a b
  exact two l (by linarith) (by linarith : 0 < α+3*tilt α) r.le
    (by linarith) p ((mul_le_mul_of_nonneg_left (saving a b) p.le).trans_lt f)

theorem strict (a : 0 < α) (b : α < 1/2) :
    ∃ c : ℝ, 1/(2*(log 2-binEntropy α)) < c ∧
      ∀ᶠ n : ℕ in atTop, c * log n < (F n α:ℝ) := by
  obtain ⟨l,r⟩ := better a b
  have g := one_div_lt_one_div_of_lt l r
  obtain ⟨c,i,h⟩ := exists_between g
  exact ⟨c,i,lower a b (lt_trans (one_div_pos.mpr (l.trans r)) i)
    ((lt_div_iff₀ l).mp h)⟩
#print axioms better
#print axioms lower
#print axioms strict
end Bounds563.Profile
