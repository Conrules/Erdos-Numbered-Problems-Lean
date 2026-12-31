import ErdosGraph3.SkewProfileClosed
import ErdosGraph3.SkewEntropyChange

/-!
# An explicit improvement over a constant tolerance

Use α−h in the first half and α+3h in the second. The
weighted mean stays fixed while the average entropy increases.
-/

noncomputable section
namespace Bounds563.Profile
open Finset SimpleGraph Filter Real Bounds563 Bounds563.Select Bounds563.Plan Bounds563.Entropy
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℝ}

def tilt (α : ℝ) := α*(1-α)*(1-2*α)/5

def gain (α : ℝ) := 2/5 * α*(1-α)*(1-2*α)^2

def exponent (α : ℝ) := 2*rate α - gain α

lemma range_tilt (a : 0 < α) (b : α < 1/2) :
    0 < tilt α ∧ 0 < α-tilt α ∧ α+3*tilt α < 1/2 := by
  have h : 0 < 1-α := by linarith
  have q : 0 < 1-2*α := by linarith
  unfold tilt
  have u : α*(1-α) ≤ 1/4 := by nlinarith [sq_nonneg (α-1/2)]
  refine ⟨by positivity,?_,?_⟩
  · have f := mul_le_mul (show 1-α ≤ 1 by linarith) (show 1-2*α ≤ 1 by linarith)
      q.le zero_le_one
    linarith only [mul_le_mul_of_nonneg_left f a.le,a]
  linarith only [mul_le_mul_of_nonneg_right u q.le,q]

theorem saving (a : 0 < α) (b : α < 1/2) :
    rate (α-tilt α) + rate (α+3*tilt α) ≤ exponent α := by
  obtain ⟨v,l,r⟩ := range_tilt a b
  have u := upper_kl l (by linarith) a (by linarith)
  have w := upper_kl (by linarith : 0 < α+3*tilt α) (by linarith) a (by linarith)
  have g : (α-tilt α-α)^2/(α*(1-α)) + (α+3*tilt α-α)^2/(α*(1-α)) = gain α := by
    have f : 0 < 1-α := by linarith
    unfold tilt gain
    field_simp
    ring
  have j : gain α = 2 * tilt α * (1-2*α) := by unfold gain tilt;ring
  unfold exponent
  linarith only [g,j,u,w,mul_le_mul_of_nonneg_left (log_odds a b) v.le]
#print axioms range_tilt
#print axioms saving
end Bounds563.Profile
